"""Prepare a registration for submission with one command (Python 3.11+).

It checks registrations in tasks/registry/ and legacy relations in catalog/knowledge/.
First every registered expected result and specialization is checked: the shape of
the entry, then what it refers to in the catalogue.  The run stops there if anything is wrong,
because everything below is derived from the registry.  Otherwise it brings the
derived files up to date: the generated Lean propositions and the bilingual
fingerprints of the registry text.  It builds the status pages without writing
them, since CI rewrites them on the default branch after the merge.  Last it
runs the model and criterion checks, which compare the entries with the
settings of the catalogue, and the check of the literature library, which
resolves every `reference`.  At the end it lists the definitions and hypothesis
predicates of relation propositions that still wait for a maintainer's signature.
It also checks verification receipts against the selected proofs. Both checks
are advisory because maintainers sign later and contributors can verify new
proofs after generating the statements.
With --check nothing is written and stale files are reported.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from itertools import groupby
from pathlib import Path

import check_core
import check_criteria
import check_i18n
import check_knowledge_catalog
import check_models
import check_references
import check_relations
import generate
import status
import tomllib
import trusted_keys
from expected_results import RegistryError, long_summaries, registry_files

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "tasks" / "registry"


def say(text, error=False):
    """Print in the order of the run, whether or not the two streams share a terminal."""
    print(text, file=sys.stderr if error else sys.stdout, flush=True)


def rel(path):
    return path.relative_to(ROOT).as_posix()


def listed(paths):
    return "、".join(rel(path) for path in paths)


def report(error):
    """Print the problems of the registry, one block per entry."""
    count = len(error.problems)
    say(f"登记有 {count} 处问题，修正后重新运行：\n", error=True)
    for (path, line, label), group in groupby(
        error.problems, key=lambda p: (p.path, p.line, p.label)
    ):
        say(f"{rel(path)}:{line}  {label}".rstrip(), error=True)
        for problem in group:
            say(f"  - {problem.message}", error=True)


def unrecorded():
    """Registry files whose bilingual text differs from its record, with the fields concerned.

    A file whose two versions do not pair up is left to the full check, which says why.
    """
    for path in registry_files(REGISTRY):
        try:
            current = check_i18n.registry_entries(path)
        except (ValueError, TypeError):
            continue
        record = REGISTRY / "i18n" / path.name
        saved = tomllib.loads(record.read_text()) if record.exists() else {}
        changed = sorted(
            key
            for key in current.keys() | saved.keys()
            if current.get(key) != saved.get(key)
        )
        if changed:
            yield path, changed


def unsigned():
    """What the relation propositions use that no maintainer has signed for, name -> digest.

    None when the existing approvals cannot be read here, for instance because no
    trusted public key was found to verify them with.
    """
    found = check_relations.units(generate.relations()[2], check_relations.interface())
    if not found:
        return {}
    try:
        return check_relations.unapproved(found, check_relations.approved())
    except (ValueError, KeyError, TypeError, OSError):
        return None


def resolve_generated_conflicts():
    """Regenerate just the conflicted Lean outputs. Never stage or commit them."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)

    stages = defaultdict(dict)
    for entry in git("ls-files", "--unmerged", "-z").split(b"\0"):
        if not entry:
            continue
        info, name = entry.split(b"\t", 1)
        mode, oid, stage = info.split()
        path = ROOT / os.fsdecode(name)
        if (
            mode != b"100644" or path.suffix != ".lean"
            or not path.is_relative_to(ROOT / generate.OUT)
            or path.resolve() != path or not path.is_file()
        ):
            raise ValueError(f"请先手工解决并暂存冲突文件 {rel(path)}。")
        stages[path][stage] = oid.decode()
    if not stages:
        say("没有未合并的文件。")
        return

    # The Tasks directory can also contain hand-written statements. Verify both
    # the registry and the provenance of every Git stage before writing anything.
    status.collect("zh")
    generate.targets()
    expected = generate.render()[0] | generate.relations()[0]
    explicit = {
        generate.module_file(ROOT, target["module"])
        for target in generate.proofs(ROOT).values() if "module" in target
    }
    pending = {}
    for path, versions in stages.items():
        if path not in expected or path in explicit or not {b"2", b"3"} <= versions.keys():
            raise ValueError(f"{rel(path)} 不是两边都生成的命题，请手工核对。")
        for oid in versions.values():
            if not git("cat-file", "blob", oid).startswith(b"module\n\n-- Generated by tasks/generate.py "):
                raise ValueError(f"{rel(path)} 在合并的一侧没有生成标记，请手工核对。")
        current = path.read_text()
        if current == expected[path]:
            continue
        if not all(re.search(rf"^{marker}", current, re.MULTILINE)
                   for marker in ("<<<<<<< ", "=======", ">>>>>>> ")):
            raise ValueError(f"{rel(path)} 缺少冲突标记，请先核对并暂存手工修改。")
        pending[path] = expected[path]

    for path, body in pending.items():
        # Replace the directory entry instead of following a hard link.
        with tempfile.TemporaryDirectory(dir=path.parent) as folder:
            tmp = Path(folder) / path.name
            tmp.write_text(body)
            tmp.replace(path)
    say(f"已核对 {len(stages)} 个生成文件，重写 {len(pending)} 个。请检查并自行暂存 {listed(stages)}。")


def prepare_registration(write, *, base=None):
    """Run the checks that must pass before reporting outstanding review and verification."""
    stale = "已过期，核对登记后运行 python3 tasks/prepare.py 更新"

    # 1. The registry itself.  Nothing derived from it is touched while it is wrong.
    try:
        state = status.collect("zh")
    except RegistryError as error:
        report(error)
        return 1
    except ValueError as error:
        say(f"目录或登记有问题，修正后重新运行：\n\n{error}", error=True)
        return 1
    claims = state["claims"]
    drafts = sum(claim["draft"] for claim in claims)
    say(
        f"登记：{len(claims)} 条预期结果（其中草稿 {drafts} 条）、"
        f"{len(state['specializations'])} 条特化，字段和引用无误。"
    )

    # A long summary is accepted; the status page prints it in one table cell.
    for entry, field, length, limit in long_summaries(REGISTRY):
        say(
            f"建议：{rel(entry.path)}:{entry.line}  {entry.label} 的 `{field}` 有 {length} 个字符，"
            f"建议不超过 {limit} 个。推导和核对脚本可写在 PR 描述中。"
        )

    failed = False

    # 2. Lean propositions.
    try:
        changed = generate.sync(check=not write)
        for problem in check_core.proof_import_problems(ROOT, generate.targets()):
            failed = True
            say(f"证明导入：{problem}", error=True)
    except ValueError as error:
        say(f"生成命题：{error}", error=True)
        return 1
    if changed and not write:
        failed = True
        say(f"生成命题：{listed(changed)} {stale}。", error=True)
    elif changed:
        say(
            f"生成命题：已更新 {listed(changed)}。CI 会编译它们，"
            "本机装有 Lean 时可先运行 lake build --wfail。"
        )
    else:
        say("生成命题：无变化。")

    # 3. Bilingual fingerprints of the registry text, then every bilingual pair.
    if write:
        for path, fields in unrecorded():
            check_i18n.run(ROOT, [path], write=True)
            say(
                f"双语指纹：已记录 {rel(path)} 中的 {'、'.join(fields)}。"
                "记录表示两种语言已逐条核对，请确认。"
            )
    try:
        pairs = check_i18n.run(ROOT, [])
        say(f"双语配对：{pairs} 组通过。")
    except (ValueError, OSError) as error:
        failed = True
        say(f"双语配对：\n{error}", error=True)

    # 4. Status pages and overviews.  CI writes them after the merge, so two
    # contributions never conflict over them; here they are only built.
    try:
        pages = {
            path
            for path, body in status.pages().items()
            if not path.exists() or path.read_text() != body
        }
    except ValueError as error:
        failed = True
        say(f"状态页：{error}", error=True)
    else:
        if pages:
            say(f"状态页：生成无误，合并后由 CI 更新 {listed(sorted(pages))}，不必提交。")
        else:
            say("状态页：生成无误，无变化。")

    # 5. The entries against the settings of the models and criteria.
    for check in (check_models, check_criteria):
        failed = bool(check.main()) or failed

    # 6. The literature library and every citation of it.
    failed = bool(check_references.report()) or failed

    # A relation can still be a task. Only theorems listed in the catalog
    # require complete evidence at this point.
    if not failed:
        for problem in check_knowledge_catalog.check(ROOT, base):
            failed = True
            say(f"知识库：{problem}", error=True)
        if failed:
            say("核对 tasks/registry/relations/ 与 catalog/knowledge/ 的正文、边界和验收记录。"
                "修正后运行 python3 tasks/check_knowledge_catalog.py --check。", error=True)

    if failed:
        say("\n还有问题未解决，见上文。", error=True)
        return 1
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="write nothing; report what is wrong or stale",
    )
    mode.add_argument(
        "--resolve-generated-conflicts",
        action="store_true",
        help="regenerate only conflicted generated Lean statements and leave the index untouched",
    )
    parser.add_argument("--base", help="target commit for the knowledge catalog transition check")
    args = parser.parse_args()
    if args.resolve_generated_conflicts:
        try:
            resolve_generated_conflicts()
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            say(f"生成文件冲突：{error}", error=True)
            return 1
        return 0
    if result := prepare_registration(write=not args.check, base=args.base):
        return result

    # 7. Signatures behind relation propositions.  Only a maintainer can give one,
    # so a missing one is reported apart from the checks above and fails nothing here.
    # The existing ones are verified with the keys in the repository, which need no
    # access to its settings. A key that the shell already set is kept.
    try:
        for name, key in trusted_keys.load().items():
            os.environ.setdefault(name, key)
    except (OSError, ValueError):
        pass
    waiting = unsigned()
    if waiting is None:
        say(
            "关系签批：本机无法用 tasks/trusted_keys.toml 中的公钥核对已有的签批，"
            "由 CI 的 relations 任务检查。"
        )
    elif waiting:
        say(
            f"关系签批：关系命题用到的 {len(waiting)} 项还没有维护者签批，"
            "合并前需要完成签批。"
        )
        for name, digest in waiting.items():
            say(f"  {name.removeprefix(check_relations.PREFIX)}  {digest}")
        say("  这不是登记的错误。贡献者不运行签批命令，在 PR 中写明等待签批即可。")

    # 8. Receipt metadata against the current registrations and composed proofs.
    # A new proof or switched corollary still needs verifier/check.py after prepare.py,
    # so report problems here and leave enforcement to CI.
    try:
        receipt_problems = sorted(check_core.receipt_metadata_problems())
    except (OSError, ValueError, KeyError, TypeError) as error:
        receipt_problems = None
        say(f"验证收据：本机无法完成元数据检查（{error}）。")
    if receipt_problems:
        say(f"验证收据：请核对以下 {len(receipt_problems)} 项收据及证明登记。")
        for problem in receipt_problems:
            say(f"  {problem}")
        say("  对于没有对应证明的收据，请补上证明或移除失效收据。")
        say("  证明登记无误且收据缺失或过时时，请将 TARGET 换成目标名并运行")
        say("  python3 verifier/check.py TARGET --self-test --receipt catalog/results/TARGET.json")

    if receipt_problems is None or receipt_problems:
        say("  修正后请运行 python3 tasks/check_core.py --check-receipt-metadata 核对。")
        summary = "登记无误。提交前请先核对验证收据。"
    elif waiting is None or waiting:
        summary = "登记无误，可以提交。"
    else:
        summary = "全部通过，可以提交。"
    if waiting:
        summary += "合并前还需维护者签批。"
    elif waiting is None:
        summary += "关系签批由 CI 核对。"
    say("\n" + summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
