"""Check signed model evidence without executing submitted code or contacting an LLM."""

import json
import re
import subprocess
from itertools import chain

import references
from awaiting import Awaiting, Stale, Unapproved, Unsigned, entry, reason
from catalog_paths import specification
from review_catalogs import definitions, units
from review_sections import changes, snapshots
from status import DRAFT, specs, visible_lines

from . import legacy
from .evaluate import require, verdict, words
from .packet import CATALOGS, binding, digest, packet
from .signatures import authenticated, canonical


def human_payload(subject, reviewer, reason):
    require(words(reviewer) and words(reason), "人工决定须署名并给出理由")
    return {
        "subject_sha256": digest(canonical(subject)),
        "reviewer": reviewer,
        "reason": reason,
    }


def human_approved(path, subject):
    """Require the signed decision of a person on exactly this subject.

    A decision that is missing, or that carries a trusted signature and was made on
    something else, raises `Unapproved`: a maintainer has to decide again. A file
    without a trusted signature raises the error of the signature check.
    """
    if not path.is_file():
        raise Unapproved(f"缺少人工决定 {path.name}")
    data = authenticated(json.loads(path.read_text()), "human")
    if data != human_payload(subject, data["reviewer"], data["reason"]):
        raise Unapproved("人工决定已过期")


def unit_subject(pages):
    return {
        path: {
            name: digest(definitions(text).encode())
            for name, text in units(pages[path].decode()).items()
        }
        for path in CATALOGS
    }


def catalog_subject(root):
    """The definitions of every unit of the three catalogues.

    Navigation, notes for authors and pointers into Lean define nothing and are
    left out, so editing them needs no new approval.
    """
    return unit_subject({path: (root / path).read_bytes() for path in CATALOGS})


def catalogs_approved(root, path):
    """Approvals signed before units were tracked cover whole pages.

    Such an approval stands while every definition equals the one on the
    approved pages, which are the current ones or a committed version that the
    signed digest authenticates.
    """
    subject = catalog_subject(root)
    if not path.is_file():
        raise Unapproved(f"缺少公共目录的人工决定 {path.name}")
    data = authenticated(json.loads(path.read_text()), "human")
    if data == human_payload(subject, data["reviewer"], data["reason"]):
        return
    current = {p: (root / p).read_bytes() for p in CATALOGS}
    for pages in chain((current,), snapshots(root, CATALOGS)):
        whole = {p: digest(pages[p]) for p in CATALOGS}
        if (
            data == human_payload(whole, data["reviewer"], data["reason"])
            and unit_subject(pages) == subject
        ):
            return
    raise Unapproved("人工决定已过期")


def stale(root, name, recorded):
    """The reason a receipt no longer covers the model, or None."""
    if recorded.get("policy") == legacy.POLICY:
        found = legacy.changed(root, name, recorded)
    else:
        now = binding(root, name)
        found = [] if recorded == now else changes(recorded, now) or ["binding"]
    return f"{name} 回执已过期，复核后有变更：" + "、".join(found) if found else None


def check_one(root, doc, *, fresh=False):
    """Verify one receipt.  A fresh receipt, added or rewritten by the change
    under review, must also name the session of its audit.

    The ways to fail are told apart for tasks/awaiting.py. No receipt on file raises
    `Unsigned`. A file without a trusted signature raises the error of the signature
    check. A receipt that carries one and is refused afterwards was issued for
    something else than what is here now, and raises `Stale`. A sound receipt whose
    verdict asks for a revision is the author's, and one that asks for a person
    raises `Unapproved` until that person has decided.
    """
    doc = specification(doc)
    name = doc.stem
    folder = root / "catalog/reviews"
    receipt = folder / f"{name}.json"
    if not receipt.is_file():
        raise Unsigned(f"缺少 catalog/reviews/{name}.json，请在双盲重建及审计后签发回执")
    payload = authenticated(json.loads(receipt.read_text()), "review")
    # A literature library that cannot be read is the author's to correct, whatever
    # the receipt says, so it is read before anything can be called stale.
    references.load_from(root)
    try:
        recorded = payload["binding"]
        expired = stale(root, name, recorded)
        require(not expired, expired)
        material = packet(root, name, whole=recorded.get("policy") == legacy.POLICY)
        for run in payload["runs"]:
            require(
                run["packet_sha256"] == digest(material.encode()),
                "盲重建材料与当前文档不符",
            )
        result = verdict(
            doc,
            payload["runs"],
            payload["audit"],
            payload["outputs"],
            material=material,
            session=fresh,
        )
        require(result == payload["result"], "回执裁决与运行证据不符")
    except ValueError as error:
        raise Stale(str(error)) from error
    require(not result["fixes"], "需要修改：" + "、".join(result["fixes"]))
    if result["manual"]:
        approval = folder / f"{name}.human.json"
        if not approval.exists():
            raise Unapproved("待人工复核：" + "、".join(result["manual"]))
        human_approved(approval, payload)
    return "通过人工复核" if result["manual"] else "通过双盲复核"


def commit(root, ref):
    """The full ID of the commit that a Git ref names: a branch, a tag or an ID.

    A base is resolved once, and every later Git call is given the full ID, so a
    branch that moves during a check cannot change what is compared. A ref that
    names no commit of this repository is refused.
    """
    found = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", "--end-of-options", ref + "^{commit}"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    require(found.returncode == 0, f"基线须为可解析为提交的 Git 引用：{ref}")
    return found.stdout.strip()


def changed_paths(root, base):
    """The paths that differ from a base commit, which `commit` has resolved."""
    out = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", base, "--"], cwd=root
    )
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "-z"], cwd=root
    )
    return set((out + untracked).decode().split("\0")) - {""}


def was_complete(root, base, rel):
    result = subprocess.run(
        ["git", "show", f"{base}:{rel}"], cwd=root, capture_output=True, check=False
    )
    return result.returncode == 0 and not is_draft(result.stdout.decode(), historical=True)


def is_draft(source, *, historical=False):
    for line in visible_lines(source):
        if DRAFT.match(line) or (historical and re.match(r"^表述状态[:：]\s*待补全", line)):
            return True
    return False


def check(root, base=None):
    """Baseline only limits legacy models which have never been changed or reviewed.

    Raises `Awaiting` when every obstacle is a signature that only a maintainer can
    supply, see tasks/awaiting.py, and ValueError when the change has to be corrected.
    """
    if base:
        base = commit(root, base)
    changed = changed_paths(root, base) if base else set()
    catalog_change = bool(changed.intersection(CATALOGS))
    prompts = {"tasks/model_review/audit.md", "tasks/model_review/blind.md"}
    # Introducing the gate does not certify or retroactively block untouched legacy files.
    revised_prompt = any(
        subprocess.run(
            ["git", "cat-file", "-e", f"{base}:{p}"],
            cwd=root,
            capture_output=True,
            check=False,
        ).returncode
        == 0
        for p in changed & prompts
    )
    review_all = not base or catalog_change or revised_prompt
    receipts = root / "catalog/reviews"
    errors, waiting = [], []
    count = 0

    def checked(label, item, files, operation, *args, **options):
        """Run one check. `files` names its receipt and the decision of a person."""
        try:
            print(f"{label} {operation(*args, **options) or '通过'}")
        except (ValueError, KeyError, TypeError, IndexError, OSError) as exc:
            why = reason(root, changed if base else None, exc, **files)
            if why:
                waiting.append((entry(item, why), f"{label}：{exc}"))
            else:
                errors.append(f"{label}：{exc}")

    catalogs = receipts / "_catalogs.human.json"
    shared = catalogs.relative_to(root).as_posix()
    if catalog_change or catalogs.exists() or shared in changed:
        checked(
            "公共目录人工审核",
            "catalogs",
            {"approval": shared},
            catalogs_approved,
            root,
            catalogs,
        )
    for doc in specs(root / "catalog/models"):
        name = doc.stem
        rel = doc.relative_to(root).as_posix()
        review = f"catalog/reviews/{name}.json"
        manual = f"catalog/reviews/{name}.human.json"
        if is_draft(doc.read_text()):
            if base and rel in changed and was_complete(root, base, rel):
                checked(
                    f"{name} 完整表述转为草稿",
                    name,
                    {"approval": manual},
                    human_approved,
                    root / manual,
                    {"draft": binding(root, name)},
                )
            continue
        if (
            review_all
            or (root / review).exists()
            or changed.intersection({rel, review, manual})
        ):
            count += 1
            checked(
                name,
                name,
                {"receipt": review, "approval": manual},
                check_one,
                root,
                doc,
                fresh=review in changed,
            )
    said = [message for _, message in waiting]
    if errors:
        raise ValueError("\n".join([*errors, *said]))
    if waiting:
        raise Awaiting([item for item, _ in waiting], "\n".join(said))
    print(f"本次需回执的完整模型：{count} 份")
