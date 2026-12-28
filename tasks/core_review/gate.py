"""Authenticate each report and the maintainer's decision on that exact report."""

import re

from awaiting import Stale, Unapproved, Unsigned
from model_review import signatures
from model_review.evaluate import require, words
from model_review.signatures import authenticated, canonical, sign
from model_review.storage import read, save

from .packet import LEDGER, change, digest, git, subject

# Keep distinct signature namespaces. Existing Lean receipts bind signatures.py.
REVIEW, HUMAN = "core-review", "core-human"
signatures.ROLES[REVIEW] = ("LEAN_REVIEW_PUBLIC_KEY", REVIEW)
signatures.ROLES[HUMAN] = ("LEAN_HUMAN_PUBLIC_KEY", HUMAN)
CHOICES = ("直接合并", "修改后合并", "拒绝合并", "暂缓判断")
QUESTIONS = ("必要性", "归属", "使用者", "数学设计", "最小性", "影响")
ANSWERS = ("合理", "存在疑问", "存在问题", "不适用", "证据不足")
HEADINGS = (
    "审核建议",
    "修改概述",
    "六项审核结果",
    "具体意见和建议",
    "需要人类裁决的事项",
)
FILES = {"review.md", "review.json", "human.json"}


def parse_report(text):
    """Extract, rather than independently transcribe, the advice and the six rows."""
    headings = list(
        re.finditer(r"^#{1,4} +([1-5])[.、] *([^\n]+)$", text, re.MULTILINE)
    )
    require(
        [(int(m[1]), m[2].strip()) for m in headings] == list(enumerate(HEADINGS, 1)),
        "请按模板给出五个编号标题",
    )
    bodies = [
        text[m.end() : end].strip()
        for m, end in zip(
            headings, [h.start() for h in headings[1:]] + [len(text)], strict=True
        )
    ]
    require(all(bodies), "报告中有空白章节")
    advice = bodies[0].replace("**", "")
    choice = next((c for c in CHOICES if advice.startswith(c)), None)
    require(
        choice and advice[len(choice) :].strip(" \t\n。,.，：:—-"),
        "需给出审核建议和理由",
    )
    results = {}
    for line in bodies[2].splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = line.strip().strip("|").split("|", 2)
        name = cells[0].strip().strip("*")
        if name not in QUESTIONS:
            continue
        require(len(cells) == 3 and name not in results, f"{name} 行缺项或重复")
        answer, evidence = cells[1].strip().strip("*"), cells[2].strip()
        require(answer in ANSWERS and words(evidence), f"{name} 缺少结论或依据")
        results[name] = {"answer": answer, "evidence": evidence}
    require(set(results) == set(QUESTIONS), "报告必须逐项回答六个问题")
    return {
        "recommendation": choice,
        "results": results,
        "report_sha256": digest(text.encode()),
    }


def folder_for(root, pr):
    require(type(pr) is int and pr > 0, "A positive PR number is required")
    folder = root / LEDGER / str(pr)
    for path in (root / "catalog", root / LEDGER, folder, *(folder / f for f in FILES)):
        require(not path.is_symlink(), f"Unexpected symlink: {path}")
    return folder


def issue(folder, binding, report, material, model, session, key, base, head):
    require(
        words(model) and words(session), "Record the actual review model and session"
    )
    payload = {
        "subject": binding,
        "base": base,
        "head": head,
        "model": model,
        "session": session,
        "packet_sha256": digest(material),
        **parse_report(report),
    }
    signed = sign(payload, key, REVIEW)
    # Check the signing identity before publishing either file.
    authenticated(signed, REVIEW)
    save(folder / "review.json", signed)
    (folder / "review.md").write_text(report, encoding="utf-8")
    return payload["recommendation"]


def reviewed(folder):
    path = folder / "review.json"
    report = folder / "review.md"
    if not path.exists() and not report.exists():
        raise Unsigned("缺少 Core 架构审核报告")
    payload = authenticated(read(path), REVIEW)
    summary = parse_report(report.read_bytes().decode())
    require(
        all(payload[k] == value for k, value in summary.items()), "报告与签名回执不一致"
    )
    require(words(payload["model"]) and words(payload["session"]), "缺少模型或会话标识")
    require(payload["subject"]["pr"] == int(folder.name), "报告属于其他 PR")
    return payload


def approve(folder, binding, reviewer, reason, key):
    payload = reviewed(folder)
    require(payload["subject"] == binding, "不能签批已过期的报告")
    require(words(reviewer) and words(reason), "维护者须署名并给出裁决理由")
    decision = {
        "review_sha256": digest(canonical(payload)),
        "reviewer": reviewer,
        "reason": reason,
    }
    signed = sign(decision, key, HUMAN)
    authenticated(signed, HUMAN)
    save(folder / "human.json", signed)


def verify(folder, binding=None):
    names = {f.name for f in folder.iterdir()} if folder.exists() else set()
    require(names <= FILES, "Unexpected file in " + str(folder))
    if "human.json" in names:
        approval = authenticated(read(folder / "human.json"), HUMAN)
        require(
            words(approval["reviewer"]) and words(approval["reason"]),
            "缺少签批人或理由",
        )
        require("review.json" in names, "签批缺少对应的报告")
    payload = reviewed(folder)
    if binding is not None and payload["subject"] != binding:
        raise Stale("Core 变更、依赖或审核规范已改变，须重新审核")
    if "human.json" not in names or approval["review_sha256"] != digest(
        canonical(payload)
    ):
        raise Unapproved("等待维护者阅读报告并签批")
    return payload["recommendation"]


def check(root, base, head, pr):
    """An archive is append-only. A PR may contribute just its own new directory."""
    ledger = root / LEDGER
    if not base:
        if ledger.exists():
            for path in ledger.iterdir():
                require(
                    path.name == str(int(path.name)), "Invalid Core review directory"
                )
                verify(folder_for(root, int(path.name)))
        return
    changed = git(
        root, "diff", "--no-renames", "--name-only", "-z", base, "--", LEDGER
    ).split("\0")
    paths = set(changed) - {""}
    delta = change(root, base, head)
    if not delta:
        require(
            not paths,
            "A PR without a Core change cannot change the Core review archive",
        )
        return
    if pr is None:
        # A push has no PR number. The merge adds a single new signed directory.
        require(paths, "Missing signed Core review in merge")
        match = re.fullmatch(rf"{LEDGER}/([1-9][0-9]*)/[^/]+", next(iter(paths)))
        require(match, "Invalid Core review path")
        pr = int(match[1])
    folder = folder_for(root, pr)
    name = folder.relative_to(root).as_posix()
    require(
        not git(root, "ls-tree", base, "--", name), "Cannot replace a past Core review"
    )
    require(
        paths <= {f"{name}/{f}" for f in FILES},
        "Unexpected change in Core review archive",
    )
    advice = verify(folder, subject(pr, delta))
    print(f"Core #{pr} · 模型建议「{advice}」，维护者已签批")
