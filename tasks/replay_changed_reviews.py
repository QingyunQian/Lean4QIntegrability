"""Replay the Lean reviews that a change can affect.

`review_lean.py check` replays every registered review. A replay contacts no reviewer
and is decided by the files it reads, so a review none of whose files changed since a
commit that passed gives the same result again. This command measures a change from
`--base` and replays the reviews whose files it touches:

- the build, shared review and replay tools, common catalogs and workflows
  (except PR formatting) reach every review, as does an unknown path;
- the mapping of an entry, its upstream receipt and the shared files of its review
  target reach the reviews of that entry;
- the English specification of an entry reaches the reviews that read a changed part
  of it, see `Scope.reach_page`, and its translation reaches none;
- the directory of one boundary or one subdomain, in the review target or among the
  signed reports, reaches that review alone;
- a new approval reaches its own review and others waiting on matching units,
  while modifying or withdrawing an approval reaches all reviews;
- a Lean module reaches the entries whose registered module imports it;
- an entry of the literature library reaches the entries whose specification names it.

The measure is sound only from a commit where every review passed. A pull request is
measured from the default branch. A push to that branch is measured with `--since`
from the newest commit of it where this job passed, see tasks/last_verified.py, and a
run of a night or by hand runs `--all`, which is `review_lean.py check`.

`--since` moves only the measure. A replay still compares the declaration of a
criterion with the one at `--base`, the commit just before the change: the crosswalk
of a criterion names the declaration it was issued against, and a criterion that
changed twice since an older commit would name another one.

With `--awaiting FILE` the reviews are replayed one at a time, and one that does not
pass is told to wait when only a maintainer can supply what it lacks, see `waits` and
tasks/awaiting.py. The command then exits with status 0 while the others pass and
appends the list to FILE. A pull request is checked in this way. Without the option
the first review that does not pass ends the replay, as on the default branch.

A review waits only for an error that is known to mean so, see `replayed` in
tasks/awaiting.py. Every other error fails the job, as it did before reviews could
wait. A report that is replayed with the tools of an earlier commit, see
tasks/lean_review_versions.py, is replayed by a command of its own, which hands the
reason back in a file.

This file is no review tool that a signed report binds, see `policy` in review_lean.py.
"""

import argparse
import json
import subprocess
import sys
from functools import cached_property
from pathlib import Path, PurePosixPath

import lean_review_inputs as inputs
from awaiting import REASONS, Unsigned, entry, record, replayed, trusted
from lean_review_inputs import git

ROOT = Path(__file__).resolve().parent.parent
# What ends a replay with a message and no traceback.
CAUGHT = (OSError, ValueError, TypeError, KeyError, IndexError, subprocess.SubprocessError)
EVERY = "every review"
LIBRARY = "catalog/references/references.bib"
REPORTS = "catalog/lean_reviews"
LEDGER = REPORTS + "/approved_units"
# Where nothing is read by a replay. `verifier/` and the task registry only feed the
# printed lists of affected tasks and proofs, which stay out of the signed result.
UNREAD = ("docs/", "verifier/", ".github/ISSUE_TEMPLATE/", ".github/pull_request_template.md")
# Files at the top of the repository that no replay reads.
UNREAD_AT_TOP = (".md", ".i18n.toml", "LICENSE", ".gitignore")
# In a specification directory: the contribution guide and the generated overview.
UNREAD_PAGES = ("README", "INDEX")
# Reviews read the English specification. The translation and the record of the pair
# belong to the bilingual check.
TRANSLATION = (".zh.md", ".i18n.toml")
# The receipt of the review that every Lean review of an entry checks first.
UPSTREAM = {"models": "catalog/reviews", "criteria": "catalog/criterion_reviews"}


def label(registration):
    name, boundary, subdomain = registration
    return f"{name}/{boundary}" if boundary else f"{name}/conditions/{subdomain}"


def report_folder(work, registration):
    name, boundary, subdomain = registration
    return work / name / boundary if boundary else work / name / "conditions" / subdomain


def entry_name(path):
    """The entry a file of a specification directory belongs to, or None for a page."""
    stem = PurePosixPath(path).name.split(".")[0]
    return None if stem in UNREAD_PAGES else stem


def library_changes(base):
    """The keys of the literature library whose entries differ between `base` and HEAD."""
    import references

    def library(commit):
        found = git("ls-tree", "--name-only", commit, "--", LIBRARY).strip()
        return references.read(git("show", f"{commit}:{LIBRARY}"))[0] if found else {}

    old, new = library(base), library("HEAD")
    return {
        key
        for key in old.keys() | new.keys()
        if key not in old
        or key not in new
        or (old[key].kind, old[key].fields) != (new[key].kind, new[key].fields)
    }


def reviewed_sections(kind):
    """The sections that the upstream review of a model or a criterion binds."""
    if kind == "models":
        from model_review.packet import REVIEWED
    else:
        from criterion_review.packet import REVIEWED
    return REVIEWED


def readings(name, kind, registrations, work, source, stated):
    """What each review of an entry reads of its specification, from the text alone.

    Returns the digests that the upstream receipt binds, then {registration: text}.
    The text of a review is the sections that its report binds, as its boundary or
    its subdomain reads them. It is None for a report that is replayed with the tools
    of an earlier commit, which may read the page in another way. `stated` gives the
    sections that the row of a subdomain is stated in besides the parameters, as the
    mapping registers them now. A change of the mapping reaches every review of the
    entry by itself.
    """
    from lean_review import conditions, packet
    from lean_review_versions import published_pilot
    from review_sections import section_digests

    blocks = packet.review_sections(name, source, kind)
    found = {}
    for registration in registrations:
        _, boundary, subdomain = registration
        if subdomain:
            found[registration] = conditions.reading(
                blocks, subdomain, stated.get(registration, ())
            )
        elif published_pilot(name, boundary, work) is not None:
            found[registration] = None
        elif kind == "models":
            found[registration] = packet.boundary_reading(blocks, boundary)
        else:
            found[registration] = blocks
    return section_digests(source, reviewed_sections(kind)), found


class Scope:
    """What a change needs of the lean-review job."""

    def __init__(self, base):
        import review_lean
        from lean_review import conditions, impact, packet, registry

        self.base = base
        self.work = ROOT / packet.WORK
        self.registrations = review_lean.registrations(self.work)
        # {subdomain registration: the sections its row is stated in besides the parameters}
        self.stated = {
            r: conditions.stated_in(r[0], r[2]) for r in self.registrations if r[2]
        }
        self.changed = inputs.changes(base)
        self.tools = inputs.tool_changes(base, self.changed)
        self.folders = {
            name: folder.relative_to(ROOT).as_posix()
            for name, folder in registry.FOLDERS.items()
        }
        self.category = dict(packet.TARGETS)
        self.documents = {
            name: (ROOT / packet.document_path(name)).read_text() for name in self.category
        }
        self.modules = {
            name: impact.imports(packet.mapping(name)["module"]) for name in self.category
        }
        self.library = None
        # {registration or EVERY: the changed paths that reach it}
        self.reasons = {}
        for path in sorted(self.changed):
            for reached in self.reach(path):
                self.reasons.setdefault(reached, []).append(path)

    def of(self, name, boundary=None, subdomain=None):
        """The registrations of an entry, or the one of a boundary or a subdomain.

        A boundary or a subdomain without a review of its own reaches every review of
        the entry: an early report of a model reads its predicates as well.
        """
        own = [r for r in self.registrations if r[0] == name]
        part = [
            r
            for r in own
            if (boundary is None or r[1] == boundary)
            and (subdomain is None or r[2] == subdomain)
        ]
        return part or own

    def reach(self, path):
        """The registrations a changed path reaches, or [EVERY]."""
        parts = PurePosixPath(path).parts
        # The separate pr workflow checks the contribution lane, title and body.
        if path == ".github/workflows/pr.yml":
            return []
        if path in inputs.BUILD or path.startswith(".github/workflows/"):
            return [EVERY]
        if path.startswith(UNREAD) or (len(parts) == 1 and path.endswith(UNREAD_AT_TOP)):
            return []
        if parts[0] == "Lean4QIntegrability" or path == "Lean4QIntegrability.lean":
            if not path.endswith(".lean"):
                return []
            module = ".".join(PurePosixPath(path).with_suffix("").parts)
            selected = [
                r for name, found in self.modules.items() if module in found for r in self.of(name)
            ]
            # The #462 exception also pins files outside the declaration's imports.
            if path.startswith("Lean4QIntegrability/Models/AlternatingPXP/"):
                from lean_review import exception_462

                case = (exception_462.TARGET, "periodic", None)
                record = self.work / case[0] / case[1] / exception_462.FILE
                if case not in selected and record.is_file():
                    selected.append(case)
            return selected
        if parts[0] == "tasks":
            return self.reach_tasks(path)
        if parts[0] == "catalog":
            return self.reach_catalog(path, parts[1:])
        return [EVERY]

    def reach_tasks(self, path):
        if path in self.tools and path not in inputs.REHEARSAL_ONLY:
            return [EVERY]
        for name, folder in self.folders.items():
            if not path.startswith(folder + "/"):
                continue
            inner = PurePosixPath(path).relative_to(folder).parts
            if inner[0] == "boundaries" and len(inner) > 2:
                return self.of(name, boundary=inner[1])
            if inner[0] == "conditions" and len(inner) > 1:
                return self.of(name, subdomain=inner[1].split(".")[0])
            return self.of(name)
        # An unrelated task, a test, a guide, the registry or a withdrawn entry.
        return []

    def reach_catalog(self, path, parts):
        kind = parts[0]
        if path == "catalog/relation_reviews/approvals.json":
            # Only check_relations.py reads these signatures.
            return []
        if path == LIBRARY:
            # A specification cites a work by its key in backticks.
            if self.library is None:
                self.library = library_changes(self.base)
            return [
                r
                for name, document in self.documents.items()
                if any(f"`{key}`" in document for key in self.library)
                for r in self.of(name)
            ]
        # Proof receipts, admission decisions and Core architecture decisions
        # have their own checks. None approves a unit of a Lean review.
        if kind in ("templates", "knowledge", "references", "results", "admissions", "core_reviews"):
            return []
        if kind in ("models", "criteria") and len(parts) == 2:
            name = entry_name(path)
            if self.category.get(name) != kind or path.endswith(TRANSLATION):
                return []
            return self.reach_page(path, name) if path.endswith(".md") else self.of(name)
        upstream = {"reviews": "models", "criterion_reviews": "criteria"}
        if kind in upstream and len(parts) == 2 and not parts[1].startswith("_"):
            name = entry_name(path)
            return self.of(name) if self.category.get(name) == upstream[kind] else []
        if path.startswith(LEDGER + "/"):
            return self.reach_ledger(path)
        if kind == "lean_reviews" and len(parts) > 3 and parts[2] == "conditions":
            return self.of(parts[1], subdomain=parts[3])
        if kind == "lean_reviews" and len(parts) > 2:
            return self.of(parts[1], boundary=parts[2])
        # The shared catalogs of sites, boundaries and terms, and their approval.
        return [EVERY]

    def reach_page(self, path, name):
        """The reviews of an entry that read a changed part of its English specification.

        A replay reads the page in two ways. It checks the upstream receipt, which
        binds a digest of each section of the model or criterion review, and it binds
        the review sections as its own boundary or subdomain reads them. A review for
        which both are the same at the base and now reads the same text again, so a
        change elsewhere on the page reaches no review, and a change in the Lean
        correspondence reaches the boundaries and subdomains that read the changed
        part. A change in a section of the upstream review reaches every review of
        the entry, which all check that receipt.

        Whatever cannot be compared reaches every review of the entry as well: a page
        that was added or removed, an upstream receipt that does not bind these
        digests, and text that the tools of today cannot split. A report that is
        replayed with the tools of an earlier commit is reached by any change of the
        page, since those tools may read it in another way.
        """
        own = self.of(name)
        if self.changed[path] != "M":
            return own
        kind = self.category[name]
        try:
            receipt = json.loads((ROOT / UPSTREAM[kind] / f"{name}.json").read_text())
            bound = receipt["payload"]["binding"]["sections"]
            before, old = readings(
                name, kind, own, self.work, git("show", f"{self.base}:{path}"), self.stated
            )
            now, new = readings(name, kind, own, self.work, (ROOT / path).read_text(), self.stated)
        except Exception:  # noqa: BLE001  Whatever fails here, replay the reviews of the entry.
            return own
        if not before == now == bound:
            return own
        return [r for r in own if old[r] is None or old[r] != new[r]]

    @cached_property
    def ledger_reports(self):
        """Signed reports whose findings a new approval may cover, read once per plan."""
        from lean_review import exception_462
        from lean_review.pipeline import fingerprint
        from model_review.signatures import authenticated
        from model_review.storage import read

        reports = {}
        for r in self.registrations:
            folder = report_folder(self.work, r)
            if (folder / exception_462.FILE).exists():
                # Only the signed snapshot has no report and no units to settle.
                # An invalid exception makes reach_ledger replay everything.
                exception_462.verify(ROOT, folder, r[0], r[1], None)
                continue
            envelope = read(folder / "report.json")
            reports[r] = fingerprint(envelope), authenticated(envelope, "lean-review")
        return reports

    @cached_property
    def previous_units(self):
        """Already approved unit digests cannot gain a first approval in this change."""
        from lean_review import units

        return units.reviewed(
            entry for entry in units.entries(self.work)
            if f"{LEDGER}/{entry['report_sha256']}.json" not in self.changed
        )

    def reach_ledger(self, path):
        """Narrow only a new approval of a current report with a matching ledger copy.

        The approval also reaches other reports awaiting the same content. An old
        entry may outlive its report. A detached addition, any change or removal,
        or anything we cannot verify here still calls for a full replay.
        """
        from lean_review import units
        from model_review.storage import read

        if self.changed[path] != "A" or PurePosixPath(path).parent != PurePosixPath(LEDGER):
            return [EVERY]
        try:
            # Read only a selector until an exact registration is found. Unlike
            # of(), an unknown selector cannot fall back to the other reports.
            approval = read(self.work / units.LEDGER / PurePosixPath(path).name)["payload"]
            if ("boundary" in approval) == ("condition" in approval):
                return [EVERY]
            owner = approval["target"], approval.get("boundary"), approval.get("condition")
            if owner not in self.registrations:
                return [EVERY]
            sha, report = self.ledger_reports[owner]
            field = "boundary" if owner[1] else "condition"
            identity = {k: report[k] for k in ("target", field, "declaration")}
            bound = units.system_units(report["result"]["binding"])
            if path != f"{LEDGER}/{sha}.json" or approval["units"] != bound:
                return [EVERY]
            # decision checks the trusted human signature, report digest, identity
            # and identical ledger copy. Replay still performs its own checks.
            status = units.decision(
                report_folder(self.work, owner), self.work, identity, sha, report["verdict"]["decision"]
            )
            if status != "human_approved":
                return [EVERY]
            reached = [owner]
            added = set(bound.items()) - self.previous_units
            for r, (_, other) in self.ledger_reports.items():
                waiting = units.waits_on(other["verdict"])
                if r == owner or not waiting or (report_folder(self.work, r) / "human.json").exists():
                    continue
                digests = units.system_units(other["result"]["binding"])
                if any((unit, digests[unit]) in added for unit in waiting):
                    reached.append(r)
            return reached
        except Exception:  # noqa: BLE001  A failed measurement must not skip validation.
            return [EVERY]

    @property
    def everything(self):
        return EVERY in self.reasons

    @property
    def selected(self):
        if self.everything:
            return list(self.registrations)
        return [r for r in self.registrations if r in self.reasons]

    @property
    def tests(self):
        # Some tests inspect the actual approval ledger and archived policies.
        # Only narrow replays of text, citations and upstream receipts can omit
        # them. A mixed change must still run any changed test.
        if self.everything or self.tools or any(
            p.startswith("tasks/test_lean_review") and p.endswith(".py") for p in self.changed
        ):
            return True
        for paths in self.reasons.values():
            for path in paths:
                if path == LIBRARY or path.startswith(("catalog/reviews/", "catalog/criterion_reviews/")):
                    continue
                if path.startswith(("catalog/models/", "catalog/criteria/")) and path.endswith(".md"):
                    continue
                return True
        return False

    @property
    def rehearsal(self):
        return bool(inputs.rehearsal_inputs(self.tools, self.changed))

    @property
    def needed(self):
        return self.tests or bool(self.reasons) or self.rehearsal

    def describe(self):
        lines = []
        if self.everything:
            shown = ", ".join(self.reasons[EVERY][:5])
            more = len(self.reasons[EVERY]) - 5
            lines.append(
                f"Every review is replayed: {shown}"
                + (f" and {more} more" if more > 0 else "")
                + f" changed since {self.base}"
            )
            return lines
        for r in self.registrations:
            if r in self.reasons:
                lines.append(f"{label(r)}: replayed, changed {', '.join(self.reasons[r])}")
            else:
                lines.append(f"{label(r)}: unchanged since {self.base}, not replayed")
        return lines


def sessions(folder):
    """The reviewer sessions behind the stages of one report."""
    found = set()
    for path in sorted(folder.glob("*.json")):
        payload = json.loads(path.read_text()).get("payload")
        if isinstance(payload, dict) and payload.get("session"):
            found.add(payload["session"])
    return found


def waits(outcome):
    """Why a review that did not pass waits for a maintainer, or None.

    `outcome` is the decision of the replay, or the error that stopped it.

    - A sound report whose verdict asks for a person waits for an approval, and so
      does one whose approval on file was signed for another report.
    - A review that lacks a signed stage or its report has not been issued, or not to
      the end: a maintainer runs it on.
    - A stage or a report with a trusted signature that no longer covers what it was
      issued for is issued again.
    - The receipt of the model or the criterion, which every replay checks first,
      says the same of itself by the class of its error, see tasks/awaiting.py.

    Everything else is left to the author and fails: a verdict that asks for a
    change or for a proof, a check file that does not state the frozen reference or
    that Lean rejects, a table of the review target that cannot be read, a file
    without a trusted signature. `replay` adds two cases that this function cannot
    see, see `removes` and `asks_the_author`.
    """
    if isinstance(outcome, str):
        return "approval" if outcome == "human" else None
    return replayed(outcome)


def removes(scope, registration):
    """Whether the change removes a signed file that the replay of this review reads.

    A review that lacks such a file was issued, and is not one that waits to be: the
    author restores the file. The checks of the receipts hold the same rule, see
    `reason` in tasks/awaiting.py.
    """
    name = registration[0]
    folder = report_folder(PurePosixPath(REPORTS), registration).as_posix() + "/"
    upstream = {
        f"{base}/{name}{end}" for base in UPSTREAM.values() for end in (".json", ".human.json")
    }
    return any(
        status == "D" and (path.startswith(folder) or path in upstream)
        for path, status in scope.changed.items()
    )


def asks_the_author(folder):
    """Whether the report on file ends in a verdict that asks its author for a change.

    The replay refuses an approval that was signed for another report in the same
    words whether the report of today asks for a person or for a change. Only the
    first waits for a maintainer.
    """
    try:
        report = json.loads((folder / "report.json").read_text())
        decision = report["payload"]["verdict"]["decision"]
    except (OSError, ValueError, KeyError, TypeError):
        return False
    return decision in ("revise", "needs_proof")


def missing_receipt(scope, name):
    """The receipt of a model that is not on file, relative to the repository, or None.

    The replay reads this file before it checks it, see `upstream` in
    tasks/lean_review/evidence.py, which every signed report binds. A model without
    a receipt would end the replay with the error of a missing file, as any other
    missing file does. A criterion says it by the class of its error.
    """
    path = f"{UPSTREAM['models']}/{name}.json"
    return path if scope.category[name] == "models" and not (ROOT / path).is_file() else None


def replay(scope, base=None, waiting=None):
    """Replay the selected reviews as `review_lean.py check` replays all of them.

    The sessions of the reviews that are not replayed count as seen, so a session
    that a changed report shares with an unchanged one is still refused. `base` is the
    commit that a replay compares a criterion declaration with, by default the one
    the change was measured from.

    `waiting` is a list that receives the reviews that wait for a maintainer. With
    it, a review that does not pass leaves the others to be replayed, and the status
    is 0 when each of them passes or waits. Without it the first error ends the
    replay.
    """
    import review_lean

    selected = scope.selected
    seen = set()
    for r in scope.registrations:
        if r not in selected:
            seen.update(sessions(report_folder(scope.work, r)))
    review_lean.command(["lake", "build", "--wfail"])
    decisions = []
    for registration in selected:
        name, boundary, subdomain = registration
        absent = missing_receipt(scope, name) if waiting is not None else None
        if absent:
            decisions.append(Unsigned(f"缺少 {absent}，请在双盲重建及审计后签发回执"))
            print(f"{label(registration)}: {decisions[-1]}", flush=True)
            continue
        try:
            decision = (
                review_lean.review_target(
                    name, boundary, scope.work, None, scope.base if base is None else base, seen
                )
                if boundary
                else review_lean.review_condition(name, subdomain, scope.work, None, seen)
            )
        except CAUGHT as error:
            if waiting is None:
                raise
            decision = error
            print(f"{label(registration)}: {type(error).__name__}: {error}", flush=True)
        decisions.append(decision)
    if waiting is not None:
        left = []
        for registration, decision in zip(selected, decisions, strict=True):
            if isinstance(decision, str) and decision in review_lean.DONE:
                continue
            why = waits(decision)
            if why and not isinstance(decision, str):
                folder = report_folder(scope.work, registration)
                if removes(scope, registration) or (why == "approval" and asks_the_author(folder)):
                    why = None
            if why:
                waiting.append(entry(label(registration), why))
                print(f"{label(registration)}: waits for a maintainer, {REASONS[why]}")
            else:
                left.append(decision)
        if not left:
            return 0
        return 2 if all(decision == "needs_proof" for decision in left) else 1
    if "revise" in decisions:
        return 1
    return 0 if all(d in review_lean.DONE for d in decisions) else 2


def replay_everything(scope, base, waiting):
    """What `review_lean.py check` does, one review at a time.

    A change of a review tool, of the toolchain or of the workflow reaches every
    review. A pull request that makes one can still hold reviews that wait, and
    `check` ends at the first of them.
    """
    import review_lean

    review_lean.command([sys.executable, "tasks/generate.py", "--check"])
    review_lean.command([sys.executable, "tasks/status.py", "--check"])
    return replay(scope, base, waiting)


def plan(base):
    """The scope of a change, or the reason why it could not be measured."""
    try:
        import review_lean

        review_lean.check_coverage()
        return Scope(base), None
    except Exception as error:  # noqa: BLE001  Whatever fails here, replay everything.
        return None, f"{type(error).__name__}: {error}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "--base",
        required=True,
        help="The commit before the change, where every review passed unless --since "
        "names an earlier one",
    )
    parser.add_argument(
        "--since",
        help="Measure the change from this commit, where every review passed, "
        "instead of --base",
    )
    parser.add_argument("--all", action="store_true", help="Replay every review")
    parser.add_argument("--plan", action="store_true", help="Say what would run, and stop")
    parser.add_argument(
        "--output", type=Path, help="With --plan, append job and step decisions here"
    )
    parser.add_argument(
        "--awaiting",
        type=Path,
        help="Replay one review at a time. When signatures are all that is missing, exit "
        "with status 0 and append the line awaiting=<JSON> here, see tasks/awaiting.py",
    )
    args = parser.parse_args()
    def commit(name):
        return git("rev-parse", "--verify", "--end-of-options", name + "^{commit}").strip()

    base = commit(args.base)
    check = [sys.executable, "tasks/review_lean.py", "check", "--base", base]
    if args.all:
        status = subprocess.call(check, cwd=ROOT)
        if args.awaiting:
            record(args.awaiting, [])
        return status
    scope, failure = plan(commit(args.since) if args.since else base)
    if scope is None:
        print(f"The change could not be measured, so every review is replayed. {failure}")
    else:
        print("\n".join(scope.describe()), flush=True)
    if args.plan:
        flags = {
            "lean_review": scope is None or scope.needed,
            "lean_review_tests": scope is None or scope.tests,
            "lean_review_replay": scope is None or bool(scope.reasons),
            "lean_review_rehearsal": scope is None or scope.rehearsal,
        }
        if not flags["lean_review"]:
            print("Nothing that the lean-review job reads changed")
        output = "".join(f"{name}={str(value).lower()}\n" for name, value in flags.items())
        print(output, end="")
        if args.output:
            with args.output.open("a") as out:
                out.write(output)
        return 0
    waiting = None
    if args.awaiting:
        trusted("LEAN_REVIEW_PUBLIC_KEY", "LEAN_HUMAN_PUBLIC_KEY")
        waiting = []
    if scope is None or (scope.everything and waiting is None):
        status = subprocess.call(check, cwd=ROOT)
    elif scope.everything:
        status = replay_everything(scope, base, waiting)
    elif not scope.selected:
        status = 0
    else:
        status = replay(scope, base, waiting)
    if args.awaiting:
        record(args.awaiting, waiting)
    return status


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CAUGHT as error:
        sys.exit(f"Lean review failed: {error}")
