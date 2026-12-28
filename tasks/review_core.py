"""Prepare, sign, approve and verify one Core architecture review. CI uses only check."""

import argparse
import subprocess
import sys
from pathlib import Path

from awaiting import Stale, Unapproved, Unsigned, entry, reason, record, trusted
from core_review.gate import approve, check, folder_for, issue
from core_review.packet import (
    CORE,
    LEDGER,
    LIBRARY,
    change,
    commit,
    git,
    packet,
    policy,
    subject,
)
from model_review.evaluate import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Checkout under review. Use tools from a trusted checkout.",
    )
    commands = parser.add_subparsers(dest="action", required=True)
    prepare, run, human, verify = [
        commands.add_parser(name) for name in ("packet", "run", "approve", "check")
    ]
    for cmd in (prepare, run, human, verify):
        cmd.add_argument("--pr", type=int, required=cmd is not verify)
        cmd.add_argument(
            "--base", required=cmd is not verify, help="Target commit or ref"
        )
    prepare.add_argument(
        "--context", type=Path, help="PR description and Core dependency report"
    )
    run.add_argument("--packet", type=Path, required=True)
    run.add_argument(
        "--report", type=Path, required=True, help="Reviewer's original Markdown"
    )
    run.add_argument("--model", required=True)
    run.add_argument("--session", required=True)
    for cmd in (run, human):
        cmd.add_argument("--key", type=Path, required=True)
    human.add_argument("--reviewer", required=True)
    human.add_argument("--reason", required=True)
    verify.add_argument(
        "--awaiting", type=Path, help="PR step output for the merge gate"
    )
    args = parser.parse_args()
    root, pr = args.root.resolve(), args.pr
    head = commit(root, "HEAD")
    base = commit(root, args.base) if args.base else None
    require(
        not git(root, "status", "--porcelain", "--", CORE, LIBRARY),
        "Commit the Core and root changes before reviewing",
    )
    if args.action == "check":
        require(pr is None or (pr > 0 and base), "Use --base with a positive --pr")
        if args.awaiting:
            require(base and pr and pr > 0, "--awaiting requires --base and --pr")
            trusted("LEAN_REVIEW_PUBLIC_KEY", "LEAN_HUMAN_PUBLIC_KEY")
        items = []
        try:
            check(root, base, head, pr)
        except (Unsigned, Stale, Unapproved) as exc:
            if not args.awaiting:
                raise
            items.append(entry(f"Core/PR-{pr}", reason(root, None, exc)))
            print(f"{exc}。等待维护者处理。")
        if args.awaiting:
            record(args.awaiting, items)
        return

    folder = folder_for(root, pr)
    require(
        not git(root, "ls-tree", base, "--", f"{LEDGER}/{pr}"),
        "Review already archived",
    )
    delta = change(root, base, head)
    require(delta, "No Core change to review")
    # Bind the same policy text that the reviewer sees in the packet.
    policy_text = policy()
    binding = subject(pr, delta, policy_text=policy_text)
    if args.action == "approve":
        approve(folder, binding, args.reviewer, args.reason, args.key)
    else:
        material = packet(root, base, head, pr, delta, policy_text=policy_text).encode()
        if args.action == "packet":
            sys.stdout.buffer.write(
                material + (args.context.read_bytes() if args.context else b"")
            )
            return
        actual = args.packet.read_bytes()
        require(actual.startswith(material), "审核材料已改变，请重新生成并复核")
        choice = issue(
            folder,
            binding,
            args.report.read_bytes().decode(),
            actual,
            args.model,
            args.session,
            args.key,
            base,
            head,
        )
        print(f"模型建议「{choice}」。仍需人工签批。")
    print(folder)


if __name__ == "__main__":
    try:
        main()
    except (
        ValueError,
        OSError,
        subprocess.CalledProcessError,
        KeyError,
        TypeError,
    ) as exc:
        sys.exit(f"Core 架构审核失败：{exc}")
