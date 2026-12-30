"""Show a frozen reference as its check file has to state it, and write it there.

A reference author writes each term before seeing the registered declaration, and the
check file states the signed term byte for byte. The definitions are printed and
written from the signed stage here, so that no term is copied by hand.
"""

import os
import re

from model_review.evaluate import require
from model_review.signatures import authenticated
from model_review.storage import read

from . import checks, conditions, matrix_reference, separation, sessions
from .packet import PREFIX, ROOT, TARGETS, mapping

NAMESPACE = "namespace ReviewChecks\n"
CLOSING = "end ReviewChecks\n"


def frozen(folder):
    """The answer of the signed reference stage in the folder of a review."""
    path = folder / "reference.json"
    require(
        path.exists(),
        f"No frozen reference in {folder}. `run` freezes it before anything else",
    )
    data = authenticated(read(path), sessions.ROLE)
    require(
        data.get("stage") == "reference" and data.get("model") == sessions.REVIEWER,
        f"{path} is not the reference stage of a review",
    )
    return data["answer"]


def check_file(name, boundary, condition):
    if condition:
        return conditions.check_file(name, condition)
    return checks.check_file(name, boundary)


def definitions(name, answer, boundary, condition):
    """The definitions a check file states for a frozen reference, by name.

    Each is written as the check compares it. Above a definition of a model whose term
    ignores a binder stands the line that keeps the linter from rejecting it. The check
    file of a predicate may set no option, and the runner adds that line when it compiles.
    """
    if condition:
        return conditions.definitions(name, condition, answer)
    found = checks.reference_definitions(name, answer, boundary)
    return {
        declared: (checks.UNUSED if checks.ignores_binder(signed_term(text)) else "") + text
        for declared, text in found.items()
    }


def signed_term(text):
    """The signed term of a reference definition: its second line without the indentation."""
    return text.split(":=\n  ", 1)[1].removesuffix("\n")


def statements(name, answer, boundary, condition):
    """The theorems about the reference whose statements the review fixes."""
    if condition:
        return list(conditions.statements(name, condition, answer).values())
    return [checks.sizes_statement(boundary), checks.author_statement(name, boundary)]


def terms(name, answer, boundary):
    """The frozen terms of a criterion, which its check file states under names of its own."""
    return {key: answer[key] for key in checks.reference_keys(name, boundary)}


def placed(source, found, label):
    """A check file with the reference definitions put in.

    A definition the file has under the same name is replaced where it stands. The
    others follow the line that opens the namespace of the checks. The rest of the file
    is left as it is.
    """
    added = []
    for declared, text in found.items():
        existing = re.compile(
            rf"^(?:{re.escape(checks.UNUSED)})?(?:noncomputable )?def {declared} :"
            r"[^\n]*:=\n  [^\n]*\n",
            re.MULTILINE,
        )
        matches = list(existing.finditer(source))
        if len(matches) == 1:
            start, end = matches[0].span()
            source = source[:start] + text + source[end:]
            continue
        require(
            not re.search(rf"\bdef {declared}\b", source),
            f"{label} defines {declared} more than once or in another form than a "
            "one-line header and the term on the next line. Remove it and write again",
        )
        added.append(text)
    if added:
        at = source.find(NAMESPACE)
        require(at >= 0, f"{label} has no line `{NAMESPACE.strip()}`")
        at += len(NAMESPACE)
        rest = source[at:]
        block = "\n" + "\n".join(added)
        source = source[:at] + block + ("" if rest.startswith("\n") else "\n") + rest
    return source


def skeleton(name, boundary=None):
    """A check file with nothing but its frame. The author adds the proofs."""
    spec = mapping(name)
    shared = matrix_reference.header(name, boundary) if boundary and separation.enabled(name) else ""
    return (
        f"import {spec['module']}\n\n{shared}"
        f"open Lean4QIntegrability {PREFIX}{spec['id']}\n\n" + NAMESPACE + "\n" + CLOSING
    )


def check_matrix_prefix(name, boundary, answer):
    """Allow extra proof imports, but no declarations before the signed terms."""
    source = checks.check_file(name, boundary).read_text()
    found = definitions(name, answer, boundary, None)
    required = placed(skeleton(name, boundary), found, name).split(CLOSING)[0].rstrip() + "\n"
    before, match, _ = source.partition(required)
    require(
        match and all(not line.strip() or re.fullmatch(r"import [\w.]+", line)
                      for line in before.splitlines()),
        "Keep the generated matrix header and signed terms together after imports",
    )


def show(name, boundary, condition, work, write):
    """Print the reference definitions of one review, or write them into its check file."""
    folder = (
        conditions.folder(work, name, condition) if condition else work / name / boundary
    )
    answer = frozen(folder)
    path = check_file(name, boundary, condition)
    label = os.path.relpath(path, ROOT)
    if not condition and TARGETS[name] != "models":
        # A criterion names its reference definitions itself, so nothing is written.
        require(
            not write,
            "The check file of a criterion states each term under a name of its own. "
            "Copy the printed terms, each on a line of its own after two spaces",
        )
        print(f"-- The frozen terms of {folder / 'reference.json'}, to state in {label}")
        for key, value in terms(name, answer, boundary).items():
            print(f"-- {key}\n  {value}")
        return 0
    found = definitions(name, answer, boundary, condition)
    proofs = statements(name, answer, boundary, condition)
    if not write:
        print(f"-- The frozen reference of {folder / 'reference.json'}, to state in {label}")
        print("\n".join(found.values()))
        print("-- The check file also proves, in namespace ReviewChecks:")
        for statement in proofs:
            print("-- " + statement.replace("\n", "\n-- "))
        return 0
    created = not path.exists()
    source = skeleton(name, boundary) if created else path.read_text()
    updated = placed(source, found, label)
    if updated != source or created:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(updated)
    state = "Created" if created else "Updated" if updated != source else "Unchanged:"
    print(f"{state} {label} with {', '.join(found)}")
    lacking = (
        conditions.unstated(name, condition, answer)
        if condition
        else checks.unstated(name, answer, boundary)
    )
    if lacking:
        print("The check file does not state yet: " + ", ".join(lacking))
    return 0
