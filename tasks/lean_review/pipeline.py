"""Orchestrate and replay the review of one registered target."""

import json
import re
from types import SimpleNamespace

from criterion_review.evaluate import shape
from criterion_review.packet import cases
from model_review.evaluate import require
from model_review.packet import digest, public_rows
from model_review.signatures import authenticated, canonical, sign
from model_review.storage import read, save
from review_catalogs import catalog_text

from . import physical, proposals, registry, sessions
from .checks import base_checks
from .controls import controls
from .discrepancy import settle
from .evidence import matrices, trees, upstream, used_evidence
from .impact import inventory
from .packet import (
    HERE,
    ROOT,
    TARGETS,
    anonymous,
    binding,
    boundary_sections,
    core,
    document_path,
    environment,
    inspect,
    mapping,
    review_sections,
    section_text,
    specification_binding,
)
from .units import OPEN_CHAIN


def fingerprint(obj):
    return digest(canonical(obj))


# The input cell of a test row that gives the whole one-site operator, as `$H_1$`.
WHOLE_OPERATOR = re.compile(r"\$\s*H_\{?1\}?\s*\$")
# What the reveal says of the statement that ties the frozen reference to the entry.
REFERENCE_CHECKED = (
    "The runner wrote this statement on the registered declaration and on the terms of "
    "reference, which definitions lists under their Lean names, and the kernel has "
    "checked its proof. The statement says nothing of a parameter value that fails a "
    "hypothesis it states, so compare each hypothesis with the specification as you "
    "compare the terms. Count each matrix entry covered by this statement as checked "
    "by Lean. Also inspect the full definition, including its behavior at other sizes."
)


def open_chain_sources(graph):
    """The Core sources that place a local term on the open chain, of those that the
    report of this graph binds.

    The unblinded reviewer of an open chain reads them whole. A source that the
    report does not bind is left out: its approval is not asked for with this report,
    so the reviewer is not handed it as if it were. A model binds `Chain.lean` alone.
    """
    bound = environment(graph)
    return [unit for unit in OPEN_CHAIN if unit in bound]


def one_site_rows(name, boundary):
    """The rows of a model's test table that give the whole one-site matrix symbolically.

    Such a row is on this boundary at N = 1. Its parameter cell begins with「Any」, so
    its result holds on a range of parameters and not at one point. Its input cell is
    `$H_1$` alone, so its result is the whole matrix. A row at fixed parameters, or one
    with a single column such as `$H_1\\lvert1\\rangle$`, is no such row: a reference
    author could complete the matrix only with knowledge from outside the row.
    """
    return [
        r
        for r in public_rows(ROOT / document_path(name)).values()
        if r[0] == f"`{boundary}`"
        and r[1].strip(" $") == "1"
        and r[2].startswith("Any")
        and WHOLE_OPERATOR.fullmatch(r[3])
    ]


def one_site_row(name, boundary):
    """The row that the one-site reference of a model is written from on this boundary."""
    rows = one_site_rows(name, boundary)
    require(
        len(rows) == 1,
        f"Expected one row of the test table that gives the whole one-site matrix of "
        f"{name}/{boundary} symbolically, and found {len(rows)}",
    )
    return rows[0]


def sizes_prompt(name, boundary):
    """Ask for the allowed sizes from the settings table alone."""
    document = (ROOT / document_path(name)).read_text()
    rows = re.findall(
        r"^\| Allowed sizes \| (.+) \|$",
        review_sections(name, document)["Hamiltonian"],
        re.MULTILINE,
    )
    require(len(rows) == 1, f"Expected one row of allowed sizes for {name}")
    return (
        "\nallowed_sizes is a single-line Lean term of type ℕ → Prop beginning "
        "'fun (N : ℕ) =>'. It holds exactly for the chain lengths that the settings row "
        f"allows on boundary {boundary}. Use only order and arithmetic on ℕ, and Even or "
        "Odd where the row needs them. Settings row for allowed sizes: " + rows[0]
    )


# Helpers that Lean generates for a definition. They are no vocabulary to write with.
GENERATED = re.compile(r"\.(?:_proof_\d+|match_\d+|casesOn|recOn|rec|mk)$")


def core_vocabulary(graph):
    """Name, type and structure fields of each Core declaration behind an entry."""
    return [
        {"name": r["name"], "type": r["type"], "fields": r["fields"]}
        for r in graph["declarations"]
        if core(r) and not GENERATED.search(r["name"])
    ]


def criterion_reference_prompt(name, blocks, boundary):
    """One prompt for every criterion. Nothing in it is written for a single criterion.

    The author gets the two defining sections, the catalog units they cite and the
    types of the Core declarations. The registered definition stays unseen.
    """
    definitions = {k: blocks[k] for k in ("Criterion condition", "Scope")}
    specification = section_text(definitions)
    material = {
        "boundary": boundary,
        "core_vocabulary": core_vocabulary(inspect(name, boundary=boundary)),
        "catalogs": {
            path: catalog_text(ROOT, specification, path)
            for path in specification_binding(name, definitions)["catalogs"]
        },
        "specification": specification,
    }
    return (
        (HERE / "reference-criterion.md").read_text()
        .replace("SYSTEM", mapping(name)["system"]).replace("BOUNDARY", boundary)
        + "\n"
        + json.dumps(material, ensure_ascii=False)
    )


def reference_prompt(name, blocks, boundary):
    """The prompts of a criterion are shared. Those of a model belong to its family."""
    if TARGETS[name] == "criteria":
        return criterion_reference_prompt(name, blocks, boundary)
    return registry.hooks(name).reference_prompt(
        name, blocks, boundary
    ) + sizes_prompt(name, boundary)


def proof_plan(name, boundary):
    """Which mutation of the target stands for each mutation the unblinded review proposed.

    A boundary of a model keeps its plan in its own directory, always in the form
    {"mutations": {...}}: the fingerprint of each proposal, and the mutation of
    VARIANTS that it is assigned to, see `proposals.assignment`. A criterion keeps one
    plan with the lemmas for its mutations and its candidate and lists each boundary
    under「<target>/<boundary>」, unless the boundary has a plan in a directory of its own.
    """
    if TARGETS[name] == "models":
        path = registry.boundary_file(name, boundary, "proof_plan.json")
        plan = read(path)
        require(
            isinstance(plan, dict)
            and set(plan) == {"mutations"}
            and isinstance(plan["mutations"], dict),
            f"{name}: {registry.BOUNDARIES}/{boundary}/{path.name} has the one form "
            '{"mutations": {...}}, without a key for the target or the boundary',
        )
        proposals.assignments(name, plan, boundary)
        return plan
    own = registry.boundary_folder(name, boundary) / "proof_plan.json"
    if own.exists():
        return read(own)
    return read(registry.folder(name) / "proof_plan.json")[f"{name}/{boundary}"]


class Pilot:
    """Immutable signed stages can be resumed. Replay never contacts a reviewer."""

    revision = None

    def __init__(self, work, key=None, issue=None):
        self.work = work
        self.key = key
        # The command that issues the stages of this folder, for a replay that finds none.
        self.issue = issue
        self.sessions = {}
        self.impact = None

    def missing(self, what):
        """What a replay says of a stage that is not on file: the folder and the command."""
        if not self.issue:
            return what
        return f"{what}. {self.work} does not hold it. Issue it with\n  {self.issue}"

    def prepare(self, name, boundary):
        """Check today's upstream approval. Replay the evidence actually used at issuance."""
        doc = ROOT / document_path(name)
        source = doc.read_text()
        blocks = boundary_sections(name, source, boundary)
        identity = specification_binding(name, blocks)
        current = upstream(name)
        require(
            doc.read_text() == source
            and specification_binding(name, blocks) == identity,
            f"Specification changed during verification: {name}",
        )
        stage = name + "-upstream"
        path = self.work / (stage + ".json")
        if path.exists():
            frozen = authenticated(read(path), sessions.ROLE)
        else:
            frozen = self.record(
                stage,
                {
                    "target": name,
                    "specification": identity,
                    "upstream_payload_sha256": fingerprint(current),
                    "evidence": used_evidence(name, current),
                },
            )["payload"]
        require(
            frozen["target"] == name and frozen["specification"] == identity,
            f"Lean 复核章节或公共目录已变化：{name}",
        )
        return blocks, frozen

    def record(self, name, data):
        path = self.work / (name + ".json")
        if not path.exists():
            require(self.key is not None, self.missing(f"Missing signed stage: {name}"))
            proposed = sign(data, self.key, sessions.ROLE)
            authenticated(proposed, sessions.ROLE)
            save(path, proposed, exclusive=True)
        record = read(path)
        require(authenticated(record, sessions.ROLE) == data, f"Stale stage: {name}")
        return record

    def report(self, data, kept=None):
        """Sign the report of this run, in place of an earlier one that differs from it.

        A report is derived from the frozen stages and the files of the target, so a
        run writes it again when they give another result. The stages themselves are
        never written again. `kept` says why the report on file has to stay, which is
        the case once a person has approved it. A replay signs nothing and requires
        the report as it stands.
        """
        path = self.work / "report.json"
        if path.exists():
            record = read(path)
            if authenticated(record, sessions.ROLE) == data:
                return record
            require(
                self.key is not None,
                "Stale report: the frozen stages and the files of the target now give "
                "another report than the one on file. `run` issues it again",
            )
            require(kept is None, kept)
        require(self.key is not None, self.missing("Missing signed stage: report"))
        proposed = sign(data, self.key, sessions.ROLE)
        authenticated(proposed, sessions.ROLE)
        save(path, proposed)
        return proposed

    def review(self, name, prompt, parent=None, resume=None):
        path = self.work / (name + ".json")
        if not path.exists():
            require(
                self.key is not None,
                self.missing(f"Missing independent review: {name}"),
            )
            sessions.answer(
                self.work, name, prompt, self.key, parent=parent, resume=resume
            )
        envelope = read(path)
        data = authenticated(envelope, sessions.ROLE)
        require(
            data["stage"] == name
            and data.get("parent") == parent
            and data["prompt_sha256"] == digest(prompt.encode())
            and data["model"] == sessions.REVIEWER,
            f"Stale or unrelated response: {name}",
        )
        sid = data["session"]
        require(
            sid and (sid == resume if resume else sid not in self.sessions.values()),
            f"Review sessions are not independent: {name}",
        )
        self.sessions[name] = sid
        return envelope

    def blind(self, name, variant, graph, aliases, boundary):
        current = graph if variant == "original" else inspect(name, variant, boundary)
        packet, table = anonymous(name, current, aliases)
        label = name + "-" + variant
        frozen = self.record(
            label + "-packet",
            {
                "target": name,
                "variant": variant,
                "boundary": boundary,
                "binding": binding(name, graph, boundary),
                "packet": packet,
                "aliases": table,
            },
        )
        prompt = (
            HERE
            / ("blind-model.md" if TARGETS[name] == "models" else "blind-criterion.md")
        ).read_text()
        blind = self.review(
            label + "-blind",
            prompt + "\n" + json.dumps(packet, ensure_ascii=False),
            fingerprint(frozen),
        )
        return table, blind

    def run_target(self, name, reference, blocks, frozen, boundary="periodic"):
        specification = section_text(blocks)
        natural = frozen["evidence"]
        graph = inspect(name, boundary=boundary)
        ref = reference["payload"]["answer"]
        # The proofs of the check file are checked before a further session starts,
        # and the unblinded reviewer is told what the kernel has checked.
        kernel = base_checks(name, ref, natural.get("cases", []), boundary)
        aliases, env = self.blind(name, "original", graph, None, boundary)
        blind = env["payload"]["answer"]
        situations = None
        reveal = {
            "specification": specification,
            "registered_boundary": boundary,
            "registered_declaration": graph["roots"][0]["name"],
            "catalogs": {
                path: catalog_text(ROOT, specification, path)
                for path in frozen["specification"]["catalogs"]
            },
            "lean_graph": graph,
            "blind": blind,
            "reference": ref,
            "aliases": aliases,
        }
        if TARGETS[name] == "models":
            # The statement that ties the reference to the registered entry, without
            # its axioms: the reviewer reads what was checked.
            reveal["reference_theorem"] = {
                key: kernel["reference"][key] for key in ("statement", "definitions")
            } | {"kernel": REFERENCE_CHECKED}
            if physical.blockade(name, boundary):
                natural = {**natural, "basis": "blockade"}
                reveal["checked_embedding"] = kernel["embedding"]
            # The specification above is the part written for this boundary. The other
            # entries of the model are left out, so that one more leaves this review valid.
            if boundary == "openFree":
                reveal["linear_locality"] = "\n".join(
                    (ROOT / file).read_text() for file in open_chain_sources(graph)
                )
            observations = matrices(
                natural, blind, aliases["parameters"], boundary=boundary
            )
            reveal["machine"] = [
                {k: x[k] for k in ("input", "source", "difference")}
                for x in observations
            ]
            required = [
                "basis",
                "operator_terms",
                "boundaries",
                "sizes",
                "parameters",
                "constraints",
                "core",
                "blind_findings",
                "lean_crosswalk",
            ]
            registry.optional(name, "reveal", reveal, boundary)
        else:
            # Every boundary of this criterion that has an entry, and its entry.
            reveal["registered_boundaries"] = mapping(name)["boundaries"]
            for field in ("applicable", "property"):
                shape(blind[field])
            situations = {k: v[0] for k, v in cases(specification).items()}
            prompt = (
                "Use only your previously frozen reading and the following situations. No tools. "
                "Return JSON keyed by each case ID plus contrast. Each value has situation, answer, reason; "
                "contrast also has alternative. Do not look up expected answers.\n"
                + json.dumps(situations, ensure_ascii=False)
            )
            probes = self.review(
                "criterion-probes", prompt, fingerprint(env), env["payload"]["session"]
            )["payload"]["answer"]
            reveal["probes"] = probes
            reveal["natural_trees"] = natural["trees"]
            observations = trees(natural, specification, blind, probes)
            reveal["differences"] = {
                f"{i}:{key}": diff
                for i, cmp in enumerate(observations)
                for pred in cmp.values()
                for key, diff in pred["differences"].items()
            }
            required = [
                "applicable",
                "property",
                "negation",
                "uniformity",
                "core",
                "clause_placement",
                "typed_scope",
                "degeneracy",
                "lean_crosswalk",
                *reveal["differences"],
                *("probe:" + k for k in probes),
            ]
        if self.revision:
            required.append("numerical_revision")
            reveal["numerical_revision"] = {
                "instruction": (
                    "blind.code is a maintainer revision, not the independent original. "
                    "Compare it with original_code. Mark numerical_revision as match only "
                    "if the edits change numerical implementation alone, preserving the "
                    "operator, parameter domain and all inputs without fitting any test."
                ),
                **self.revision["payload"],
            }
        reveal["required_checks"] = required
        prompt = (
            (HERE / "audit.md").read_text()
            + "\n"
            + json.dumps(reveal, ensure_ascii=False)
        )
        audit = audit_fields(
            self.review(name + "-audit", prompt, fingerprint(reveal))["payload"][
                "answer"
            ]
        )
        validate_audit(audit, required)
        if self.revision:
            require(audit["checks"]["numerical_revision"]["status"] == "match",
                    "Independent audit did not confirm the numerical revision")
        if TARGETS[name] == "models":
            proposals.validate(name, boundary, audit["mutations"])
        variant = registry.settings(name, boundary).BLIND_CONTROL
        alt, control_reading = self.blind(
            name, variant, graph, aliases["constants"], boundary
        )
        require(
            alt["parameters"] == aliases["parameters"],
            "Control changed its parameter mapping",
        )
        result = {
            "observations": observations,
            "kernel": kernel,
            "controls": controls(name, boundary),
            "binding": binding(name, graph, boundary),
        }
        if TARGETS[name] == "models":
            # A claimed mismatch is evaluated on the registered declaration before it counts.
            result["discrepancies"] = {
                key: settle(name, boundary, natural, blind, aliases["parameters"], row)
                for key, row in audit["checks"].items()
                if row["status"] == "mismatch"
            }
        # The affected tasks and proofs change with every registration, so they are
        # reported at each run and stay out of the signed result.
        self.impact = inventory(name, graph, boundary)
        plan = proof_plan(name, boundary)
        require(
            all(result["binding"][k] == v for k, v in frozen["specification"].items()),
            f"Lean 复核章节在运行期间发生变化：{name}",
        )
        if TARGETS[name] == "models":
            # Each proposal is settled on its own entry. The rows of CASES above cover
            # the mutations that no proposal uses, such as the blind control.
            result["mutations"] = proposals.settle_all(
                name,
                boundary,
                natural,
                blind,
                aliases["parameters"],
                audit["mutations"],
                plan,
            )
            result["unassigned_mutations"] = proposals.pending(result["mutations"])
            result["unmatched_plan_entries"] = proposals.unmatched(
                audit["mutations"], plan
            )
        else:
            result["unassigned_mutations"] = [
                m
                for m in audit["mutations"]
                if plan["mutations"].get(fingerprint(m)) not in result["controls"]
            ]
        run = SimpleNamespace(
            boundary=boundary,
            natural=natural,
            blind=blind,
            aliases=aliases,
            audit=audit,
            # The blind reading of the mutated declaration and its parameter mapping.
            control=control_reading["payload"],
            control_parameters=alt["parameters"],
            variant=variant,
            observations=observations,
            situations=situations,
            plan=plan,
            result=result,
        )
        result.update(registry.hooks(name).finish(name, run))
        if self.revision:
            result["numerical_revision"] = fingerprint(self.revision)
        return result


def audit_fields(answer):
    """Index each signed finding by its ID, retaining every finding in the original answer."""
    checks = answer["checks"]
    if isinstance(checks, list):
        ids = [row.get("id") if isinstance(row, dict) else None for row in checks]
        require(
            all(isinstance(key, str) and key for key in ids)
            and len(set(ids)) == len(ids),
            "Missing or duplicate audit check ID: checks is an object keyed by the "
            "check IDs, or a list whose rows each carry their ID in the field id",
        )
        return {**answer, "checks": dict(zip(ids, checks, strict=True))}
    require(isinstance(checks, dict), "Expected named audit checks")
    return answer


def validate_audit(audit, required):
    require(
        set(required) <= set(audit["checks"]),
        "Unblinded audit does not cover every required check",
    )
    require(
        audit["candidate"] and audit["mutations"] and audit["coverage"],
        "Incomplete audit evidence",
    )
    for key, row in audit["checks"].items():
        require(
            row["status"] in ("match", "mismatch", "extension", "unclear")
            and all(
                isinstance(row[k], str) and row[k].strip()
                for k in ("evidence", "location")
            ),
            f"Invalid audit finding: {key}",
        )
        if ":structure:" in key and row["status"] == "match":
            require(
                all(row.get(k) for k in ("left_to_right", "right_to_left")),
                f"Missing equivalence: {key}",
            )
