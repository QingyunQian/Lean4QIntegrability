"""Signed review stages and the read-only CI gate."""

import references
from awaiting import Awaiting, Stale, Unapproved, Unsigned, entry, reason
from catalog_paths import english_path
from model_review.evaluate import require, words
from model_review.gate import changed_paths, human_payload, is_draft
from model_review.packet import digest
from model_review.signatures import authenticated, canonical
from model_review.storage import read
from review_catalogs import catalog_text, definitions
from review_sections import changes, scope, section_digests
from status import specs

from . import legacy
from .evaluate import checks_required, compare, review_id, validate_answer, verdict
from .packet import (
    CATALOGS,
    HERE,
    PROMPTS,
    REVIEWED,
    baseline,
    binding,
    cases,
    change_summary,
    document,
    impact,
    key_of,
    packet,
    packet_id,
    previous,
    source_items,
)

REVIEW = "criterion-review"
HUMAN = "criterion-human"
FOLDER = "catalog/criterion_reviews"


def stale(root, name, recorded):
    """The reason a receipt no longer covers the criterion, or None."""
    if recorded.get("policy") == legacy.POLICY:
        found = legacy.changed(root, name, recorded)
    else:
        now = binding(root, name)
        found = [] if recorded == now else changes(recorded, now) or ["binding"]
    return f"{name} 回执已过期，复核后有变更：" + "、".join(found) if found else None


def frozen(root, name, answer, model, session):
    source = (root / document(root, name)).read_text()
    require(not is_draft(source), "草稿只过格式检查")
    require(words(session) and words(model), "冻结须记录模型和会话标识")
    key = packet_id(root, name)
    require(answer["packet_id"] == key, "回答引用的盲审材料已过期")
    validate_answer(source, answer)
    return {
        "stage": "blind",
        "packet_id": key,
        "session": session,
        "model": model,
        "answer": answer,
    }


def cited_packet(root, name, run, *, whole):
    """The packet_id a frozen answer must cite, or None once the blind material has changed.

    A frozen answer depends on the blind packet alone, so it outlives edits to
    the sources and the expected results.  A v4 freeze recorded its receipt
    binding, whose digest named the packet, and the digest of that packet.
    """
    if "packet_id" in run:
        return run["packet_id"] if run["packet_id"] == packet_id(root, name) else None
    identity = run["binding"]
    if run["packet_sha256"] == digest(packet(root, name, identity, whole=whole).encode()):
        return digest(canonical(identity))
    return None


def open_runs(root, name, freezes, *, whole=False):
    require(len(freezes) == 2, "需要两份签名冻结记录")
    runs = [authenticated(f, REVIEW) for f in freezes]
    source = (root / document(root, name)).read_text()
    for run in runs:
        key = cited_packet(root, name, run, whole=whole)
        require(
            run["stage"] == "blind" and key is not None,
            "冻结材料已过期或与判据不符",
        )
        require(run["answer"]["packet_id"] == key, "盲审回答引用了其他材料")
        validate_answer(source, run["answer"])
    require(runs[0]["session"] != runs[1]["session"], "需要两个独立盲审会话")
    return runs


def reveal(root, name, freezes, base):
    base = baseline(root, base)
    identity = binding(root, name)
    runs = open_runs(root, name, freezes)
    context = impact(root, name, base)
    source = (root / document(root, name)).read_text()
    reviewed = scope(source, REVIEWED)
    return {
        "instructions": (HERE / "audit.md").read_text(),
        "review_id": review_id(identity, runs, context),
        "new_entry": context["previous"] is None,
        "document": reviewed,
        "catalogs": {p: definitions(catalog_text(root, reviewed, p)) for p in CATALOGS},
        "sources": source_items(source, references.load_from(root)),
        "cases": cases(source),
        "checks_required": checks_required(source, runs, context),
        "comparison": compare(runs),
        "runs": runs,
        "impact": context,
    }


def report(root, name, freezes, audit, base):
    identity = binding(root, name)
    materials = reveal(root, name, freezes, base)
    result = verdict(
        (root / document(root, name)).read_text(),
        identity,
        materials["runs"],
        materials["impact"],
        audit,
        references.load_from(root),
    )
    require(identity == binding(root, name), "签发期间输入发生变化")
    return {
        "stage": "review",
        "binding": identity,
        "freezes": freezes,
        "impact": materials["impact"],
        "audit": audit,
        "result": result,
    }


def verified_report(root, name, base=None):
    """The receipt of a criterion, once it is found to cover the criterion as it stands.

    The three ways to fail are told apart for tasks/awaiting.py. No receipt on file
    raises `Unsigned`. A file without a trusted signature raises the error of the
    signature check. A receipt that carries one and is refused afterwards was issued
    for something else than what is here now, and raises `Stale`.
    """
    path = root / FOLDER / f"{name}.json"
    if not path.is_file():
        raise Unsigned(f"缺少 {FOLDER}/{name}.json，请在双盲重建及揭题后签发回执")
    data = authenticated(read(path), REVIEW)
    # A literature library that cannot be read is the author's to correct, whatever
    # the receipt says, so it is read before anything can be called stale.
    library = references.load_from(root)
    try:
        identity = data["binding"]
        require(data["stage"] == "review", f"{name} 回执须为揭题后签发的报告")
        expired = stale(root, name, identity)
        require(not expired, expired)
        runs = open_runs(
            root, name, data["freezes"], whole=identity["policy"] == legacy.POLICY
        )
        if base:
            require(
                data["impact"] == impact(root, name, base),
                "修改影响与当前 PR 基线或登记不符，请重新揭题",
            )
        result = verdict(
            (root / document(root, name)).read_text(),
            identity,
            runs,
            data["impact"],
            data["audit"],
            library,
        )
        require(result == data["result"], "回执裁决与证据不符")
    except ValueError as error:
        raise Stale(str(error)) from error
    return data


def awaiting(name, manual):
    """The findings a reviewer has to decide and the command that records the decision."""
    return "\n".join(
        [
            f"等待人工裁决，共 {len(manual)} 项：",
            *(f"  {i}. {item}" for i, item in enumerate(manual, 1)),
            f"  签批：python3 tasks/review_criteria.py approve {name}"
            ' --key "$HUMAN_KEY" --reviewer "$REVIEWER" --reason "$REASON"',
        ]
    )


def check_person(root, name, subject):
    """Require the signed decision of a person on exactly this subject.

    A decision that is missing, or that carries a trusted signature and was made on
    something else, raises `Unapproved`: a maintainer has to decide again.
    """
    path = root / FOLDER / f"{name}.human.json"
    if not path.is_file():
        raise Unapproved(f"缺少 {FOLDER}/{name}.human.json，等待人工裁决")
    data = authenticated(read(path), HUMAN)
    if data != human_payload(subject, data["reviewer"], data["reason"]):
        raise Unapproved("人工决定已过期")


def revised(root, base, name, source):
    """Whether a change reaches what the review read.  Other edits need no new audit."""
    _, old = previous(root, base, name, key_of(source))
    return old is None or section_digests(old, REVIEWED) != section_digests(
        source, REVIEWED
    )


def check(root, base=None):
    """Verify the receipt of every complete criterion that the change reaches.

    Raises `Awaiting` when every obstacle is a signature that only a maintainer can
    supply, see tasks/awaiting.py, and ValueError when the change has to be corrected.
    """
    if base:
        base = baseline(root, base)
    changed = changed_paths(root, base) if base else set()
    all_inputs = {*CATALOGS, *(f"tasks/criterion_review/{p}" for p in PROMPTS)}
    review_all = not base or not changed.isdisjoint(all_inputs)
    errors, waiting = [], []
    count = 0
    for doc in specs(root / "catalog/criteria"):
        name = english_path(doc).stem
        rel = document(root, name)
        receipt = f"{FOLDER}/{name}.json"
        approval = f"{FOLDER}/{name}.human.json"
        touched = rel in changed
        try:
            source = doc.read_text()
            if is_draft(source):
                if touched:
                    _, old = previous(root, base, name, key_of(source))
                    if old is not None and not is_draft(old, historical=True):
                        check_person(root, name, {"draft": binding(root, name)})
                continue
            if (
                not review_all
                and not (root / receipt).exists()
                and changed.isdisjoint({rel, receipt, approval})
            ):
                continue
            count += 1
            touched = touched and revised(root, base, name, source)
            if touched:
                print(change_summary(name, impact(root, name, base)))
            payload = verified_report(root, name, base if touched else None)
            result = payload["result"]
            require(not result["fixes"], "需要修改：" + "、".join(result["fixes"]))
            if result["manual"]:
                if not (root / approval).is_file():
                    raise Unapproved(awaiting(name, result["manual"]))
                check_person(root, name, payload)
            print(f"{name} {'人工裁决通过' if result['manual'] else '自动通过'}")
        except (ValueError, KeyError, TypeError, IndexError, OSError) as exc:
            why = reason(
                root, changed if base else None, exc, receipt=receipt, approval=approval
            )
            if why:
                waiting.append((entry(name, why), f"{name}：{exc}"))
            else:
                errors.append(f"{name}：{exc}")
    said = [message for _, message in waiting]
    if errors:
        raise ValueError("\n".join([*errors, *said]))
    if waiting:
        raise Awaiting([item for item, _ in waiting], "\n".join(said))
    print(f"本次需回执的完整判据 {count} 份")
