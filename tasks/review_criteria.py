"""判据盲审、揭题、签发与 CI 回执校验。"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

from awaiting import Awaiting, record, trusted
from check_criteria import registration_summary
from criterion_review.gate import (
    FOLDER,
    HUMAN,
    REVIEW,
    check,
    frozen,
    report,
    reveal,
    verified_report,
)
from criterion_review.packet import (
    baseline,
    binding,
    change_summary,
    document,
    impact,
    packet,
)
from model_review.evaluate import require
from model_review.gate import human_payload, is_draft
from model_review.signatures import sign
from model_review.storage import read, save
from status import ROOT


WAITING = "判据复核无误，以下各项等待维护者签发回执或签批，不需要作者修改："


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    commands = parser.add_subparsers(dest="command", required=True)
    gate = commands.add_parser("check", help="离线校验证据及裁决")
    gate.add_argument(
        "--base",
        help="PR 基线的 Git 提交，可以是分支名、标签或提交 ID，先解析为完整的提交 ID；"
        "省略时盘点全部完整判据",
    )
    gate.add_argument(
        "--awaiting",
        type=Path,
        help="只差维护者的签名时以状态 0 退出，并把等待的各项以 awaiting=<JSON> 一行"
        "追加到这个文件，见 tasks/awaiting.py；CI 只在 PR 上使用",
    )
    cmds = {
        k: commands.add_parser(k)
        for k in ("packet", "impact", "freeze", "reveal", "run", "approve")
    }
    for cmd in cmds.values():
        cmd.add_argument("name", help="判据文件名，不带 .zh.md 或 .md")
    cmds["impact"].add_argument(
        "--base", required=True, help="变更前的 Git 提交：分支名、标签或提交 ID"
    )
    freeze = cmds["freeze"]
    freeze.add_argument("answer", type=Path)
    freeze.add_argument("--model", required=True)
    freeze.add_argument("--session", required=True)
    for k in ("freeze", "run", "approve"):
        cmds[k].add_argument("--key", type=Path, required=True)
    for k in ("freeze", "run"):
        cmds[k].add_argument("--out", type=Path, required=True)
    for k in ("reveal", "run"):
        blind = cmds[k].add_mutually_exclusive_group(required=True)
        blind.add_argument("--runs", nargs=2, type=Path)
        blind.add_argument(
            "--reuse",
            action="store_true",
            help="沿用现有回执中的两份签名冻结；盲审材料未变、只需重新揭题时使用",
        )
        cmds[k].add_argument(
            "--base",
            required=True,
            help="复核所比较的变更前 Git 提交：分支名、标签或提交 ID",
        )
    cmds["run"].add_argument("--audit", type=Path, required=True)
    approve = cmds["approve"]
    approve.add_argument("--kind", choices=("review", "draft"), default="review")
    approve.add_argument("--reviewer", required=True)
    approve.add_argument("--reason", required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.command == "check":
        if args.awaiting:
            trusted("CRITERION_REVIEW_PUBLIC_KEY", "CRITERION_HUMAN_PUBLIC_KEY")
        try:
            check(root, args.base)
        except Awaiting as pending:
            if not args.awaiting:
                raise
            record(args.awaiting, pending.items)
            print(f"{WAITING}\n{pending}")
            return 0
        if args.awaiting:
            record(args.awaiting, [])
        return 0
    name = args.name
    path = root / document(root, name)
    if args.command == "packet":
        print(packet(root, name), end="")
    elif args.command == "impact":
        context = impact(root, name, baseline(root, args.base))
        # Combine translations only in the display copy of the review context.
        for versions in context["registrations"].values():
            for row in versions.values():
                if row:
                    row["summary"] = registration_summary(row)
        print(change_summary(name, context))
    elif args.command == "freeze":
        run = frozen(root, name, read(args.answer), args.model, args.session)
        save(args.out, sign(run, args.key, REVIEW), exclusive=True)
    elif args.command in ("reveal", "run"):
        if args.reuse:
            freezes = read(root / FOLDER / f"{name}.json")["payload"]["freezes"]
        else:
            freezes = [read(p) for p in args.runs]
        if args.command == "reveal":
            print(
                json.dumps(
                    reveal(root, name, freezes, args.base), ensure_ascii=False, indent=2
                )
            )
        else:
            data = report(root, name, freezes, read(args.audit), args.base)
            save(args.out, sign(data, args.key, REVIEW))
            print(json.dumps(data["result"], ensure_ascii=False))
            return {"pass": 0, "revise": 1, "human": 2}[data["result"]["decision"]]
    else:
        if args.kind == "draft":
            require(is_draft(path.read_text()), "只能为草稿签发降级决定")
            subject = {"draft": binding(root, name)}
        else:
            subject = verified_report(root, name)
            require(
                subject["result"]["decision"] == "human", "只有待人工裁决的判据可以签批"
            )
        decision = human_payload(subject, args.reviewer, args.reason)
        save(root / FOLDER / f"{name}.human.json", sign(decision, args.key, HUMAN))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Awaiting as pending:
        sys.exit(f"{WAITING}\n{pending}")
    except (
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        OSError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(f"判据复核失败：{error}")
