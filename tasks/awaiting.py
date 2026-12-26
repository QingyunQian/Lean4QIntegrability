"""What a check of signed reviews waits for that no author can supply (Python 3.11+).

Seven jobs of the workflow wait for signatures. These are core-review, model-review,
criterion-review, admission-review, lean-review, relations and knowledge. Until then nothing is wrong
with a pull request and nothing is left for its author to do. A failed job would say
the opposite, so each of these checks tells three results apart.

- It passes.
- It fails, and the change has to be corrected.
- It waits: the only obstacle is a signature. The items it waits for are listed
  here, each with one of the reasons of `REASONS`.

A check that is given `--awaiting FILE` exits with status 0 in the third case and
appends the line `awaiting=<JSON list>` to FILE, which the workflow passes as the
file of the outputs of the step. The job `checks` collects the lists, see
tasks/merge_gate.py, and the workflow `merge-gate` shows them on the pull request as
a pending commit status, see tasks/merge_status.py. Without the option a check that
waits exits with a status other than 0, as it has to on the default branch, where
nothing may wait.

A review that did not pass waits for a maintainer in three cases, and the check that
found it says which by the class of the error it raises, at the place where it knows.

- `unsigned`: no signed review is on file yet, see `Unsigned`.
- `stale`: the review on file carries a trusted signature and no longer covers what
  it was issued for, see `Stale`. Only a maintainer can issue it again, whether the
  file came with the commit the change is measured from or a maintainer pushed it to
  the branch of the pull request. The log of the job says what changed.
- `approval`: the review is sound and lacks the signed decision of a person, or the
  decision on file carries a trusted signature and no longer covers the review, see
  `Unapproved`.

Every other error is left to the author, and the check fails: a mistake in a file
that the check reads before the review, a file without a trusted signature, a review
whose verdict asks for a revision. So does a review or a decision that the change
itself removes.

No signed report binds this file, see `policy` in tasks/review_lean.py.
"""

import json
import os
import re

# Each reason with what the log of a job says of it.
REASONS = {
    "unsigned": "no signed review yet",
    "stale": "the signed review no longer covers this change and is issued again",
    "approval": "waits for the signed approval of a maintainer",
}
# The name of an item, as the workflow `merge-gate` accepts it. That workflow treats
# what a run of a pull request recorded as data, and shows a name only in this form.
ITEM = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_./'-]{0,159}")
# More items than this are refused: no pull request waits for so many signatures.
LIMIT = 200
# How the messages begin with which the replay of a Lean review refuses what only a
# maintainer can supply. The replay raises them in tasks/lean_review/pipeline.py,
# units.py and crosswalk.py, and every signed report binds those files, so they cannot
# raise an error of their own class for this without every report being issued again.
# A stage that is on file is authenticated before any of these is raised, so none of
# them stands for a file without a trusted signature. tasks/test_lean_review_changes.py
# holds each message against the file that raises it.
MISSING = ("Missing signed stage: ", "Missing independent review: ")
OUTDATED = (
    "Stale stage: ",
    "Stale report: ",
    "Stale or unrelated response: ",
    "Lean 复核章节或公共目录已变化：",
    "Criterion crosswalk was issued against a different base declaration",
)
UNDECIDED = ("Human decision does not apply to this report", "The approval is missing from ")


class Awaiting(ValueError):
    """Everything checked is sound, and `items` wait for a maintainer."""

    def __init__(self, items, message):
        super().__init__(message)
        self.items = items


class Unsigned(ValueError):
    """No signed review is on file."""


class Stale(ValueError):
    """A review with a trusted signature no longer covers what it was issued for."""


class Unapproved(ValueError):
    """A sound review lacks the signed decision of a person, or holds one that does not cover it."""


def entry(item, reason):
    """One item of a list. A character that `ITEM` does not allow becomes `_`."""
    if reason not in REASONS:
        raise ValueError(f"Unknown reason to wait: {reason}")
    name = re.sub(r"[^A-Za-z0-9_./'-]", "_", item)[:160]
    if not ITEM.fullmatch(name):
        name = "_" + name[:159]
    return {"item": name, "reason": reason}


def valid(items):
    """Whether this is a list as `entry` builds it. Read from a run, it is not trusted."""
    return (
        isinstance(items, list)
        and len(items) <= LIMIT
        and all(
            isinstance(row, dict)
            and set(row) == {"item", "reason"}
            and isinstance(row["item"], str)
            and ITEM.fullmatch(row["item"]) is not None
            and isinstance(row["reason"], str)
            and row["reason"] in REASONS
            for row in items
        )
    )


def reason(root, changed, error, receipt=None, approval=None):
    """Why a check of one signed review that did not pass waits for a maintainer, or None.

    `error` is what the check raised. `receipt` and `approval` are the paths of the
    signed review and of the decision of a person, relative to `root`, and `changed`
    holds the paths that differ from the commit the change is measured from, or is
    None when there is no such commit. They are read for one thing: a file that the
    change removes is the author's to restore.
    """

    def removed(path):
        return bool(path) and changed is not None and path in changed and not (root / path).is_file()

    if isinstance(error, Unsigned):
        return None if removed(receipt) else "unsigned"
    if isinstance(error, Stale):
        return "stale"
    if isinstance(error, Unapproved):
        return None if removed(approval) else "approval"
    return None


def ran_a_command(error):
    """Whether the error came out of a function named `command`.

    The replay of a Lean review reports a command that failed with what the command
    printed, and a check file can make Lean print any text, also one of the messages
    above. An error of a command therefore never waits.
    """
    trace = error.__traceback__
    while trace is not None:
        if trace.tb_frame.f_code.co_name == "command":
            return True
        trace = trace.tb_next
    return False


def replayed(error):
    """Why an error that stopped the replay of a Lean review waits for a maintainer, or None.

    The receipt of the model or the criterion says so by the class of its error. The
    replay itself says so by its message, see `MISSING`, `OUTDATED` and `UNDECIDED`.
    It raises ValueError itself: a subclass, such as the error of a file that is no
    JSON or of a check file that asks its author for a proof, is none of them.
    """
    for kind, why in ((Unsigned, "unsigned"), (Stale, "stale"), (Unapproved, "approval")):
        if isinstance(error, kind):
            return why
    if type(error) is not ValueError or ran_a_command(error):
        return None
    text = str(error)
    for begins, why in ((MISSING, "unsigned"), (OUTDATED, "stale"), (UNDECIDED, "approval")):
        if text.startswith(begins):
            return why
    return None


def hand_back(path, error):
    """Write why `error` waits, if it does, where `handed_back` reads it.

    A report that was issued with the tools of an earlier commit is replayed by a
    command of its own, see tasks/lean_review_versions.py. A command that fails says
    nothing of why, so the reason crosses in a file.
    """
    why = replayed(error)
    if why:
        with open(path, "w", encoding="utf-8") as out:
            json.dump({"waits": why, "message": str(error)}, out)


def handed_back(path):
    """Raise the error that `hand_back` wrote down, in the class of its reason."""
    try:
        with open(path, encoding="utf-8") as source:
            said = json.load(source)
    except (OSError, ValueError):
        return
    kinds = {"unsigned": Unsigned, "stale": Stale, "approval": Unapproved}
    if (
        isinstance(said, dict)
        and set(said) == {"waits", "message"}
        and said["waits"] in kinds
        and isinstance(said["message"], str)
    ):
        raise kinds[said["waits"]](said["message"])


def trusted(*names):
    """Require the public keys of a check before anything is told to wait.

    Without them no signature can be told to be trusted, and a run that was set up
    wrongly must not look like one that waits.
    """
    missing = [name for name in names if not os.environ.get(name, "").strip()]
    if missing:
        raise ValueError("Set the trusted public keys: " + ", ".join(missing))


def record(path, items):
    """Append the list to the file of step outputs, on one line."""
    if not valid(items):
        raise ValueError("Malformed list of what a check waits for")
    with open(path, "a", encoding="utf-8") as out:
        out.write("awaiting=" + json.dumps(items, separators=(",", ":")) + "\n")


def lines(items):
    """One line of a log for each item."""
    return [f"  {row['item']}: {REASONS[row['reason']]}" for row in items]
