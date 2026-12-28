"""Offline model review tools. Only the 'check' command is needed in CI."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

from awaiting import Awaiting, record, trusted
from model_review.evaluate import require
from model_review.gate import catalog_subject, check, human_payload, stale
from model_review.packet import binding, digest, packet
from model_review.runner import evaluate, frozen_run
from model_review.signatures import authenticated, canonical, sign
from model_review.storage import read, save
from status import ROOT


WAITING = "模型复核无误，以下各项等待维护者签发回执或签批，不需要作者修改："


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    commands = parser.add_subparsers(dest="command", required=True)
    gate = commands.add_parser("check", help="校验回执，不调用 LLM 或执行重建代码")
    gate.add_argument(
        "--base",
        help="变更前的 Git 提交，可以是分支名、标签或提交 ID，先解析为完整的提交 ID；"
        "省略时检查全部完整模型",
    )
    gate.add_argument(
        "--awaiting",
        type=Path,
        help="只差维护者的签名时以状态 0 退出，并把等待的各项以 awaiting=<JSON> 一行"
        "追加到这个文件，见 tasks/awaiting.py；CI 只在 PR 上使用",
    )
    cmds = {
        key: commands.add_parser(key) for key in ("packet", "freeze", "run", "approve")
    }
    for p in cmds.values():
        p.add_argument("name", help="模型文档的文件名，不带 .zh.md 或 .md")
    freeze = cmds["freeze"]
    freeze.add_argument("folder", type=Path)
    freeze.add_argument("--session", required=True)
    freeze.add_argument("--model", required=True)
    freeze.add_argument("--out", type=Path, required=True)
    freeze.add_argument("--key", type=Path, help="见证盲审交付时间点的复核运行者密钥")
    run = cmds["run"]
    blind = run.add_mutually_exclusive_group(required=True)
    blind.add_argument("--runs", nargs=2, type=Path)
    blind.add_argument(
        "--reuse",
        action="store_true",
        help="沿用现有回执中的两份盲重建；盲审材料未变、只需重新审核时使用",
    )
    run.add_argument("--audit", type=Path, required=True)
    run.add_argument("--out", type=Path, required=True)
    run.add_argument(
        "--key", type=Path, help="复核运行者的 SSH 签名密钥，省略时输出未签名报告"
    )
    approve = cmds["approve"]
    approve.add_argument(
        "--kind", choices=("model", "catalogs", "draft"), default="model"
    )
    approve.add_argument("--reviewer", required=True)
    approve.add_argument("--reason", required=True)
    approve.add_argument("--key", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.command == "check":
        if args.awaiting:
            trusted("MODEL_REVIEW_PUBLIC_KEY", "MODEL_HUMAN_PUBLIC_KEY")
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
    require(re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*", name), "无效模型文件名")
    if args.command == "packet":
        print(packet(root, name), end="")
    elif args.command == "freeze":
        frozen = frozen_run(root, name, args.folder, args.model, args.session)
        witness = (
            sign({"stage": "blind", "run": frozen}, args.key, "review")
            if args.key
            else frozen
        )
        save(args.out, witness, exclusive=True)
        print(f"{args.session} SHA-256 {digest(canonical(frozen))}")
    elif args.command == "run":
        if args.reuse:
            # The signed receipt already witnesses that both were frozen before its audit.
            receipt = read(root / "catalog/reviews" / f"{name}.json")
            runs = authenticated(receipt, "review")["runs"]
        else:
            runs = []
            for path in args.runs:
                witness = read(path)
                if "signature" in witness:
                    sealed = authenticated(witness, "review")
                    require(sealed["stage"] == "blind", "需要签名的盲审交付物")
                    runs.append(sealed["run"])
                else:
                    require(
                        not args.key, "正式签发前，两份盲审交付物须在揭题前分别签名冻结"
                    )
                    runs.append(witness)
        result = evaluate(root, name, runs, read(args.audit))
        save(args.out, sign(result, args.key, "review") if args.key else result)
        print(json.dumps(result["result"], ensure_ascii=False))
        return {"pass": 0, "revise": 1, "human": 2}[result["result"]["decision"]]
    else:
        folder = root / "catalog/reviews"
        if args.kind == "catalogs":
            require(name == "catalogs", "公共目录审批使用名称 catalogs")
            name = "_catalogs"
            subject = catalog_subject(root)
        elif args.kind == "draft":
            subject = {"draft": binding(root, name)}
        else:
            subject = authenticated(read(folder / f"{name}.json"), "review")
            require(not stale(root, name, subject["binding"]), "不能批准过期的检查")
            require(
                subject["result"]["manual"] and not subject["result"]["fixes"],
                "只能裁决转人工且无硬性错误的回执",
            )
        approval = human_payload(subject, args.reviewer, args.reason)
        save(folder / f"{name}.human.json", sign(approval, args.key, "human"))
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
        sys.exit(f"模型复核失败：{error}")
