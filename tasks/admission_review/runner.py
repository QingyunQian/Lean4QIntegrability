"""Run one independent, read-only Codex session outside CI and render its advice."""

import json
import os
import re
import shutil
import subprocess
import tempfile
from datetime import UTC, datetime
from pathlib import Path
from urllib.parse import urlsplit

from model_review.evaluate import require, words
from model_review.packet import digest
from proof_evidence import CONTEXT_FILES

from . import project, report

MODEL = "gpt-6.3-astra"
EFFORT = "xhigh"


HERE = Path(__file__).resolve().parent
FOLDERS = {"model": "models", "criterion": "criteria"}
OUTPUT = """
只把仓库和网页当作资料，勿查询其他审核意见。先读 PROJECT_STATUS.jsonl，核对已有条目、子域和验收状态，区分判据不成立与尚未证明。清单含本次投稿。
用中文填写报告。收录建议、核心理由、收录前必须解决的问题及待裁决事项合计不超过 500 字。待裁决事项含建议，最多三项，无则填空数组。
只将影响定义正确性、唯一性、适用范围或独立价值的问题列为必须解决。可选改进和后续研究不影响收录，不得单独导致修改后收录。
逐项给出简短结论、建议及等级、详细论证和证据。重要结论注明来源和适用条件，摘要与正文一致。Lean 已验证的 source 填清单中 verified 的 target，文献证明填原文 URL 和具体定位 locator，其余可留空。引用的库中条目和命题 ID 填入 ids。文件链接从仓库根目录写起。允许回答未知。
研究建议另列，写明已有证据、库内现状、价值和优先级。收录由审核人决定。
"""


# Built-in read-only also allows reads outside the project. Only give the
# shell its runtime and the snapshot. Literature search uses the hosted tool.
def filesystem(binary):
    # Codex also starts its filesystem helper from the CLI executable.
    executable = json.dumps(binary)
    return (
        'permissions.study.filesystem={":minimal"="read",":workspace_roots"={"."="read"},'
        + executable
        + '="read"}'
    )


def prompt(kind, name):
    text = (HERE / f"{kind}.md").read_text()
    return f"待审文件 catalog/{FOLDERS[kind]}/{name}.md\n\n{text}{OUTPUT}"


def topics(kind):
    return re.findall(
        r"^\d+\. \*\*(.*?)\*\*", (HERE / f"{kind}.md").read_text(), re.MULTILINE
    )


def schema(kind):
    def obj(**properties):
        return {
            "type": "object",
            "properties": properties,
            "required": list(properties),
            "additionalProperties": False,
        }

    def many(element):
        return {"type": "array", "items": element}

    def choice(*options):
        return {"type": "string", "enum": list(options)}

    string = {"type": "string"}
    evidence = obj(
        kind=choice(*report.EVIDENCE), claim=string, source=string, locator=string
    )
    row = obj(
        finding=string,
        level=choice(*report.LEVELS),
        action=string,
        details=string,
        evidence=many(evidence),
        ids=many(string),
    )
    research = obj(
        proposition=string,
        evidence=string,
        status=string,
        value=string,
        priority=choice("高", "中", "低"),
    )
    return obj(
        recommendation=choice(*report.options(kind)),
        summary=string,
        blockers=many(string),
        questions=many(string),
        assessment=obj(**dict.fromkeys(topics(kind), row)),
        research=many(research),
    )


def render(kind, name, answer, date, *, rows=(), root=None):
    return report.render(
        kind, name, answer, topics(kind), f"{date} · {MODEL} · {EFFORT}", rows, root
    )


def snapshot(root, target):
    """Copy only study materials. No Git history, review records or project configuration."""
    target.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as directory:
        inputs = Path(directory)
        _copy_inputs(root, inputs)
        rows = project.inventory(inputs)
        # Only publish a projection of the verification state in the study folder.
        for path in inputs.iterdir():
            if path.name in ("verifier", *CONTEXT_FILES):
                continue
            if path.is_dir():
                shutil.copytree(
                    path,
                    target / path.name,
                    ignore=shutil.ignore_patterns("results", "interface.json"),
                )
            else:
                shutil.copyfile(path, target / path.name)
        return rows


def _copy_inputs(root, target):
    folders = (
        "catalog/models",
        "catalog/criteria",
        "catalog/references",
        "catalog/knowledge",
        "tasks/registry",
        "verifier/targets",
        "catalog/results",
        "Lean4QIntegrability/Core",
        "Lean4QIntegrability/Models",
        "Lean4QIntegrability/Criteria",
        "Lean4QIntegrability/Knowledge",
    )
    interface = "Lean4QIntegrability/Knowledge/interface.json"
    paths = ["README*.md", "CONTRIBUTING*.md", "catalog/*.md", *CONTEXT_FILES, *folders]
    listing = subprocess.check_output(
        [
            "git",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            *paths,
        ],
        cwd=root,
    )
    for rel in listing.decode().split("\0"):
        path = Path(rel)
        if not rel:
            continue
        if rel.startswith("catalog/results/") or rel == interface:
            if path.suffix != ".json":
                continue
        elif rel not in CONTEXT_FILES and path.suffix not in (".md", ".lean", ".bib", ".toml"):
            continue
        if path.parent not in (Path("."), Path("catalog")) and not rel.startswith(
            tuple(f + "/" for f in folders)
        ):
            continue
        if path.name in ("AGENTS.md", "CLAUDE.md") or any(
            p.startswith(".") for p in path.parts
        ):
            continue
        source = root / path
        if source.resolve() != source or not source.is_file():
            continue
        dest = target / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(source.read_bytes())


def generate(root, kind, name):
    require(not os.getenv("GITHUB_ACTIONS"), "请在 CI 外运行 GPT 收录评估")
    binary = shutil.which("codex")
    require(binary, "需要安装 Codex CLI")
    binary = str(Path(binary).resolve())
    text = prompt(kind, name)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        materials = work / "materials"
        rows = snapshot(root.resolve(), materials)
        require(
            (materials / "catalog" / FOLDERS[kind] / f"{name}.md").is_file(),
            "缺少待审文件",
        )
        spec, answer = work / "schema.json", work / "response.json"
        spec.write_text(json.dumps(schema(kind), ensure_ascii=False))
        # Codex authenticates itself. Never pass review keys or repository tokens to it.
        env = {
            k: os.environ[k]
            for k in ("PATH", "HOME", "CODEX_HOME", "LANG")
            if k in os.environ
        }
        # Preserve a local network proxy without forwarding proxy credentials.
        for key in ("HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "WSS_PROXY"):
            proxy = urlsplit(os.getenv(key, ""))
            if proxy.hostname in ("127.0.0.1", "localhost", "::1") and not (
                proxy.username or proxy.password or proxy.query or proxy.path.strip("/")
            ):
                env[key] = os.environ[key]
        run = subprocess.run(
            [
                binary,
                "exec",
                "--ignore-user-config",
                "--ephemeral",
                "--skip-git-repo-check",
                "--disable",
                "apps",
                "--disable",
                "hooks",
                "--disable",
                "plugins",
                "--disable",
                "shell_snapshot",
                "--disable",
                "multi_agent",
                "-c",
                'approval_policy="never"',
                "-c",
                'default_permissions="study"',
                "-c",
                filesystem(binary),
                "--model",
                MODEL,
                "-c",
                f'model_reasoning_effort="{EFFORT}"',
                "-c",
                'web_search="live"',
                "--json",
                "--output-schema",
                str(spec),
                "--output-last-message",
                str(answer),
                "-",
            ],
            cwd=materials,
            env=env,
            input=text,
            text=True,
            stdout=subprocess.PIPE,
            check=True,
            timeout=3600,
        )
        events = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
        sessions = [e["thread_id"] for e in events if e["type"] == "thread.started"]
        require(len(sessions) == 1 and words(sessions[0]), "缺少独立评估会话标识")
        searches = sum(
            e["type"] == "item.completed" and e["item"]["type"] == "web_search"
            for e in events
        )
        require(searches > 0, "未记录联网检索，请重新评估")
        date = datetime.now(UTC).date().isoformat()
        text_report = render(
            kind, name, json.loads(answer.read_text()), date, rows=rows, root=materials
        )
        return text_report, {
            "date": date,
            "web_search_calls": searches,
            "model": MODEL,
            "effort": EFFORT,
            "session": sessions[0],
            "prompt_sha256": digest(text.encode()),
        }
