"""模型与判据收录评估。复核运行者生成报告，审核人独立决定，CI 只验签。"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

from admission_review import runner
from awaiting import Stale, Unapproved, Unsigned, entry, record, trusted
from catalog_paths import specs
from criterion_review import packet as criterion
from model_review import packet as model
from model_review.evaluate import require, words
from model_review.gate import (
    changed_paths,
    commit,
    human_payload,
    is_draft,
    was_complete,
)
from model_review.signatures import ROLES, authenticated, canonical, sign
from model_review.storage import read, save
from review_sections import section_digests
from status import ROOT

FOLDER = Path("catalog/admissions")
# Freeze only the pre-rollout inputs. Even a full check without Git history can
# distinguish an existing entry from a new one or an edit to its reviewed text.
LEGACY = runner.HERE / "legacy.json"
# Reuse the domain keys, with separate SSH namespaces from fidelity reviews.
for kind in runner.FOLDERS:
    for duty in ("review", "human"):
        role = f"{kind}-admission-{duty}"
        ROLES[role] = (f"{kind.upper()}_{duty.upper()}_PUBLIC_KEY", role)


def subject(root, kind, name):
    require(re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*", name), "无效的条目名")
    item = f"{runner.FOLDERS[kind]}/{name}"
    path = root / f"catalog/{item}.md"
    require(
        path.resolve() == path and not is_draft(path.read_text()),
        "需要完整的普通英文表述文件",
    )
    # Same mathematical text, catalogue units and editions as the fidelity review.
    # Changing how a blind session is prompted does not change an admission.
    data = (model if kind == "model" else criterion).binding(root, name)
    inputs = {k: data[k] for k in ("sections", "catalogs", "references")}
    return {
        "item": item,
        "input_sha256": model.digest(canonical(inputs)),
        "sections_sha256": model.digest(canonical(data["sections"])),
    }


def section_hash(kind, source):
    titles = (model if kind == "model" else criterion).REVIEWED
    return model.digest(canonical(section_digests(source, titles)))


def files(root, item):
    folder = root / FOLDER
    paths = tuple(folder / (item + ext) for ext in (".md", ".json", ".human.json"))
    require(
        all(p.resolve() == p and not p.is_symlink() for p in paths),
        "评估目录和文件不得为符号链接",
    )
    return paths


def assess(root, kind, name, key):
    before = subject(root, kind, name)
    report, receipt, _ = files(root, before["item"])
    text, run = runner.generate(root, kind, name)
    require(before == subject(root, kind, name), "评估期间表述发生变化，请重新评估")
    payload = {**before, **run, "report_sha256": model.digest(text.encode())}
    signed = sign(payload, key, f"{kind}-admission-review")
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(text)
    save(receipt, signed)
    print(f"请审核人阅读 {report} 并决定是否收录。")


def verified(root, kind, current):
    report, receipt, _ = files(root, current["item"])
    if not receipt.is_file():
        raise Unsigned("等待复核运行者生成并签署收录评估")
    require(report.is_file(), "评估报告缺失")
    return verify_bytes(kind, current, read(receipt), report.read_bytes())


def verify_bytes(kind, current, envelope, content):
    """Also used by the trusted PR publisher after the input check has passed."""
    data = authenticated(envelope, f"{kind}-admission-review")
    require(
        model.digest(content) == data["report_sha256"],
        "评估报告缺失或与签名不符",
    )
    require(
        words(data["session"])
        and words(data["date"])
        and re.fullmatch(r"[a-f0-9]{64}", data["prompt_sha256"])
        and type(data["web_search_calls"]) is int
        and data["web_search_calls"] > 0,
        "缺少会话、日期、联网检索或提示词记录",
    )
    require(
        data["model"] == runner.MODEL and data["effort"] == runner.EFFORT,
        "收录评估使用的模型或推理强度不符",
    )
    if any(data[k] != v for k, v in current.items()):
        raise Stale("表述、依赖的目录定义或文献版本已变化，须重新评估")
    return data


def decide(root, kind, name, decision, reviewer, reason, key):
    data = verified(root, kind, subject(root, kind, name))
    _, _, approval = files(root, data["item"])
    payload = {**human_payload(data, reviewer, reason), "decision": decision}
    save(approval, sign(payload, key, f"{kind}-admission-human"))
    print(f"{approval} · {decision}")


def check_decision(path, kind, data):
    if not path.is_file():
        raise Unapproved("请审核人阅读报告并签署收录决定")
    signed = authenticated(read(path), f"{kind}-admission-human")
    expected = human_payload(data, signed["reviewer"], signed["reason"])
    if signed["subject_sha256"] != expected["subject_sha256"]:
        raise Unapproved("收录决定与当前评估不符，请审核人重新决定")
    require(
        signed == {**expected, "decision": "accept"}, "审核人未同意收录，请查阅签批理由"
    )


def check(root, base=None):
    """Return only actionable waits. Invalid signatures and refusals always fail."""
    legacy = read(LEGACY)
    changed = changed_paths(root, base) if base else set()
    waiting, errors, allowed = [], [], set()
    for kind, folder in runner.FOLDERS.items():
        for doc in specs(root / "catalog" / folder):
            name = doc.stem
            item = f"{folder}/{name}"
            paths = files(root, item)
            allowed.update(paths)
            if is_draft(doc.read_text()):
                continue  # A downgrade still needs the existing fidelity approval.
            rel = doc.relative_to(root).as_posix()
            current = subject(root, kind, name)
            removed = [
                p
                for p in paths
                if p.relative_to(root).as_posix() in changed and not p.exists()
            ]
            if removed:
                errors.append(f"{item} 删除了收录凭证 {removed[0].name}")
                continue
            if (
                not any(p.exists() for p in paths)
                and legacy.get(item) == current["input_sha256"]
                and (rel not in changed or was_complete(root, base, rel))
            ):
                continue
            try:
                data = verified(root, kind, current)
                check_decision(paths[2], kind, data)
                print(f"{item} 已签批收录")
            except (Unsigned, Stale, Unapproved) as exc:
                why = {Unsigned: "unsigned", Stale: "stale", Unapproved: "approval"}[
                    type(exc)
                ]
                waiting.append(entry(item, why))
                print(f"{item} · {exc} · {paths[0].relative_to(root)}")
            except (ValueError, KeyError, TypeError, OSError) as exc:
                errors.append(f"{item} · {exc}")
    for p in (root / FOLDER).rglob("*"):
        if p.is_symlink() or (p.is_file() and p not in allowed):
            errors.append(f"无法匹配收录凭证 {p.relative_to(root)}")
    require(not errors, "\n".join(errors))
    return waiting


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="投稿所在的 Git 工作区")
    subs = parser.add_subparsers(dest="command", required=True)
    for cmd in ("assess", "decide"):
        sub = subs.add_parser(cmd)
        sub.add_argument("kind", choices=runner.FOLDERS)
        sub.add_argument("name", help="英文文件名去掉 .md")
        sub.add_argument("--key", type=Path, required=True)
        if cmd == "decide":
            sub.add_argument("--decision", choices=("accept", "decline"), required=True)
            sub.add_argument("--reviewer", required=True)
            sub.add_argument("--reason", required=True)
    gate = subs.add_parser("check")
    gate.add_argument("--base", help="目标分支基线，另查撤回凭证和草稿转完整")
    gate.add_argument("--awaiting", type=Path, help="仅在 PR 中将待签名事项写入该文件")
    args = parser.parse_args()
    root = args.root.resolve()
    if args.command == "assess":
        assess(root, args.kind, args.name, args.key)
    elif args.command == "decide":
        decide(
            root,
            args.kind,
            args.name,
            args.decision,
            args.reviewer,
            args.reason,
            args.key,
        )
    else:
        if args.awaiting:
            trusted(
                *(
                    f"{k.upper()}_{d}_PUBLIC_KEY"
                    for k in runner.FOLDERS
                    for d in ("REVIEW", "HUMAN")
                )
            )
        waits = check(root, commit(root, args.base) if args.base else None)
        if args.awaiting:
            record(args.awaiting, waits)
        elif waits:
            sys.exit("等待收录评估或审核人签批")


if __name__ == "__main__":
    try:
        main()
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(f"收录评估失败：{error}")
