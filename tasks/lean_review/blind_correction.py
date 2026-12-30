"""Bounded repairs of numerical implementations, isolated from the frozen audit."""

import json

from model_review import runner
from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated, sign
from model_review.storage import read, save

from . import blind_history, blind_replay, registry, sessions
from .blind_screen import BUDGET, base_cases, examine, feedback, probes
from .packet import HERE
from .pipeline import Pilot, audit_fields, fingerprint

MAX_REPAIRS = 2


class Attempts:
    """One budget per signed reading, including failures before an audit exists."""

    def __init__(self, pilot, envelope, aliases):
        self.pilot = pilot
        body = envelope["payload"]
        self.label = body["stage"] + "-repair-"
        self.turns = [body]
        self.parent = fingerprint(envelope)
        self.answer = body["answer"]
        require(
            isinstance(self.answer, dict)
            and isinstance(self.answer.get("code"), str)
            and self.answer["code"].strip()
            and isinstance(self.answer.get("reading"), str)
            and self.answer["reading"].strip()
            and isinstance(self.answer.get("ambiguities"), list),
            "A frozen mathematical reading, ambiguities and code are required",
        )
        self.aliases = aliases["parameters"]
        self.history = []
        self.after_audit = None

    def resolve(self, cases, *, audit=None, control=False):
        """Recheck failures on replay. Only the first passing code can advance."""
        context = fingerprint(
            {
                "image": runner.IMAGE,
                "limits": BUDGET,
                "cases": cases,
                "aliases": self.aliases,
                "audit": fingerprint(audit) if audit else None,
                "control": control,
            }
        )
        first = True
        while True:
            i = len(self.turns)
            prefix = self.label + str(i)
            saved = blind_replay.stored(self.pilot, prefix + "-trace")
            if audit is None and saved and saved["audit"] is not None:
                if not self.pilot.key:
                    # This version was rejected AFTER the original audit. Its base
                    # inputs will be re-executed with all other cases below.
                    self.after_audit = saved
                    return self.answer
                saved = None
            binding = {
                "program": digest(self.answer["code"].encode()),
                "audit": fingerprint(audit) if audit else None,
                "machine": self.pilot.first_machine if audit and first and not control else None,
            }
            samples, metrics, rows = examine(
                self.answer["code"], self.aliases, cases, control=control
            )
            if any(m["wall_ms"] is not None for m in metrics):
                print(
                    "Blind execution metrics",
                    prefix,
                    "audit" if audit else "initial",
                    json.dumps(metrics, separators=(",", ":")),
                    flush=True,
                )
            if saved:
                require(
                    all(fingerprint(saved[k]) == fingerprint(v) for k, v in binding.items()),
                    "Stale stage: repair trace",
                )
                issues = blind_replay.check_rejection(
                    cases,
                    saved["samples"],
                    samples,
                    rows,
                    control,
                    label=prefix,
                    portable=audit is not None
                    and not control
                    and not self.pilot.key
                    and (self.pilot.work / (prefix + "-code.json")).exists(),
                )
            else:
                issues = blind_replay.flatten(rows)
            kinds = {issue["kind"] for issue in issues}
            if audit is None:
                # Let a complete execution reach the audit with its differences
                # intact. With partial output, sign ALL issues before resuming.
                kinds.discard("numerical")
            if not kinds:
                require(not saved, "Unexpected repair trace for a successful program")
                if self.history and audit is not None:
                    self.pilot.evidence(
                        self.label + "accepted",
                        {
                            "parent": self.parent,
                            "context": context,
                            "answer": fingerprint(self.answer),
                            "session": self.turns[0]["session"],
                        },
                    )
                return self.answer
            if audit is None and self.pilot.new_stage(prefix + "-failure"):
                require(
                    not (self.pilot.work / (self.pilot.audit_label + ".json")).exists(),
                    "Execution before the frozen audit has changed",
                )
            failure = self.pilot.evidence(
                prefix + "-failure",
                {
                    "parent": self.parent,
                    "context": context,
                    "issues": issues,
                    "session": self.turns[0]["session"],
                },
            )
            require(
                fingerprint(failure["payload"]["issues"]) == fingerprint(issues),
                "Changed signed discrepancy",
            )
            trace = blind_replay.keep_trace(
                self.pilot, prefix, failure, binding, samples, metrics, saved
            )
            require(
                i <= MAX_REPAIRS,
                "Blind repair limit reached. Preserve all signed records for review.",
            )
            prompt = feedback(kinds)
            label = prefix + "-code"
            fresh = self.pilot.new_stage(label)
            if fresh and self.pilot.key:
                blind_history.verify(self.turns)
            response = self.pilot.review(
                label,
                prompt,
                parent=fingerprint(failure),
                resume=self.turns[0]["session"],
            )
            self.pilot.keep(label, response)
            body = response["payload"]
            proposal = body["answer"]
            require(
                isinstance(proposal, dict)
                and set(proposal) == {"code"}
                and isinstance(proposal["code"], str)
                and proposal["code"].strip()
                and proposal["code"] != self.answer["code"],
                "Repair must supply only a changed implementation",
            )
            self.turns.append(body)
            if fresh and self.pilot.key:
                blind_history.verify(self.turns)
            self.parent = fingerprint(response)
            self.history.append(
                {"failure": failure["payload"], "response": self.parent, "trace": trace}
            )
            first = False
            # Never let the reply change the reading, ambiguities, or metadata.
            self.answer = {**self.answer, "code": proposal["code"]}


class _Recheck(Exception):
    """Restart the ordinary kernel and matrix checks with the two amended programs."""


class ModelPilot(Pilot):
    """Tell each new model reader the budget. Honor the prompt of a frozen stage."""

    def review(self, name, prompt, parent=None, resume=None):
        if name.endswith("-blind"):
            path = self.work / (name + ".json")
            old = authenticated(read(path), sessions.ROLE) if path.exists() else None
            if not old or old["prompt_sha256"] != digest(prompt.encode()):
                prompt = BUDGET + prompt
        return super().review(name, prompt, parent, resume)


class NumericalPilot(ModelPilot):
    """Specialize only the boundary driver. Predicate receipts keep their original tools."""

    audit_label = None

    def new_stage(self, label):
        if (self.work / (label + ".json")).exists():
            return False
        require(
            not self.closed and not self.remaining,
            "Missing or out-of-order repair stage",
        )
        return True

    def keep(self, label, envelope):
        self.remaining.discard(label)
        self.stages[label] = fingerprint(envelope)

    def evidence(self, label, data):
        self.new_stage(label)
        envelope = self.record(label, {"stage": label, **data})
        self.keep(label, envelope)
        return envelope

    def review(self, name, prompt, parent=None, resume=None):
        path = self.work / (name + ".json")
        if (name == self.audit_label or name.endswith("-blind")) and not path.exists():
            require(
                not self.closed and not self.remaining,
                "Missing original stage in repair history",
            )
        if name == self.audit_label:
            prefix = (HERE / "audit.md").read_text() + "\n"
            reveal = json.loads(prompt.removeprefix(prefix))
            if self.initial_failures:
                # The original auditor must also see disagreements from partial
                # runs that could not produce every matrix before a correction.
                reveal["pre_audit_failures"] = self.initial_failures
                parent = fingerprint(reveal)
                prompt = prefix + json.dumps(reveal, ensure_ascii=False)
            self.reveal = prompt
            if self.rechecking:
                # The first pass verified the old prompt, observations and signature.
                # Its claims are still mandatory. A fresh audit below sees the new code.
                return self.audit
            if self.historical is not None:
                # Reconstitute only the original audit prompt. Its signature,
                # parent and prompt digest must still match byte for byte.
                reveal.update(blind=self.historical, machine=self.first_machine)
                prompt = prefix + json.dumps(reveal, ensure_ascii=False)
                parent = fingerprint(reveal)
            else:
                self.first_machine = reveal["machine"]
        envelope = super().review(name, prompt, parent, resume)
        if name == self.audit_label:
            self.audit = envelope
            self.first_reveal = prompt
        return envelope

    def blind(self, name, variant, graph, aliases, boundary):
        if self.rechecking:
            return self.effective[variant]
        table, envelope = super().blind(name, variant, graph, aliases, boundary)
        chain = Attempts(self, envelope, table)
        self.chains[variant] = chain
        packet = read(self.work / f"{name}-{variant}-packet.json")
        require(fingerprint(packet) == envelope["payload"]["parent"], "Blind packet changed")
        chain.packet = authenticated(packet, sessions.ROLE)["packet"]
        if variant == "original":
            self.original_table = table
            answer = chain.resolve(self.base)
            self.initial_failures = [
                {"answer": turn["answer"], "failure": record["failure"]}
                for turn, record in zip(chain.turns[:-1], chain.history, strict=True)
            ]
            if chain.after_audit is not None:
                # Offline only. Never ask for a new answer based on these inputs.
                # The ordinary pilot computes all observations, controls and
                # proofs on the live amended program. No recorded matrix enters it.
                self.historical = answer
                self.first_machine = chain.after_audit["machine"]
                prior = read(self.work / (self.audit_label + ".json"))
                signed = authenticated(prior, sessions.ROLE)
                require(fingerprint(prior) == chain.after_audit["audit"], "Stale stage: audit")
                cases = probes(
                    self.natural,
                    registry.settings(name, boundary),
                    audit_fields(signed["answer"]),
                    boundary,
                )
                answer = chain.resolve(self.base + cases, audit=prior)
            self.before_audit = answer
            return table, {"payload": {"answer": answer}}

        # Pilot calls the paired control only after authenticating and validating
        # the audit. No author-selected proof plan can choose the repair inputs.
        settings = registry.settings(name, boundary)
        require(
            variant == settings.BLIND_CONTROL
            and table["parameters"] == self.chains["original"].aliases,
            "Control changed its parameter mapping",
        )
        original = self.chains["original"]
        audit = audit_fields(self.audit["payload"]["answer"])
        new_cases = probes(self.natural, settings, audit, boundary, control=True)
        if self.historical is not None:
            require(fingerprint(self.audit) == original.after_audit["audit"], "Audit changed")
            answer = original.answer
        else:
            old_cases = probes(self.natural, settings, audit, boundary)
            answer = original.resolve(self.base + old_cases, audit=self.audit)
        control = chain.resolve(self.base + new_cases, audit=self.audit, control=True)
        self.effective = {
            "original": (self.original_table, {"payload": {"answer": answer}}),
            variant: (table, {"payload": {**envelope["payload"], "answer": control}}),
        }
        if answer != self.before_audit:
            raise _Recheck
        return self.effective[variant]

    def run_target(self, name, reference, blocks, frozen, boundary="periodic"):
        self.audit_label = name + "-audit"
        self.natural = frozen["evidence"]
        self.base = base_cases(self.natural, boundary)
        self.chains, self.stages = {}, {}
        self.historical = None
        self.remaining = {p.stem for p in self.work.glob("*-repair-*.json")}
        self.closed = (self.work / "report.json").exists()
        self.rechecking = False
        try:
            result = super().run_target(name, reference, blocks, frozen, boundary)
        except _Recheck:
            self.rechecking = True
            result = super().run_target(name, reference, blocks, frozen, boundary)
        if self.stages:
            require(
                self.remaining <= {name + "-repair-audit", name + "-repair-audit-request"},
                "Extraneous repair stages after first success",
            )
            if self.key and not self.closed:
                for chain in self.chains.values():
                    if chain.history:
                        blind_history.verify(chain.turns)
            result["blind_repairs"] = self.independent_audit(name)
        require(not self.remaining, "Extraneous repair stages after first success")
        for label, sha in self.stages.items():
            require(
                fingerprint(read(self.work / (label + ".json"))) == sha,
                "Repair record changed during review",
            )
        return result

    def independent_audit(self, name):
        """A new session examines code and evidence, without replacing any old finding."""
        audit = audit_fields(self.audit["payload"]["answer"])
        required = [
            *audit["checks"],
            "implementation",
            "candidate",
            *(fingerprint(m) for m in audit["mutations"]),
        ]
        prefix = (HERE / "audit.md").read_text() + "\n"
        original = json.loads(self.first_reveal.removeprefix(prefix))
        current = json.loads(self.reveal.removeprefix(prefix))
        require(
            {**original, "machine": current["machine"], "blind": current["blind"]} == current,
            "Audit inputs changed during blind repair",
        )
        material = {
            "reveal": current,
            "original_observations": original["machine"],
            "original_audit": audit,
            "audit_sha256": fingerprint(self.audit),
            "required": required,
            "programs": {
                variant: {
                    "packet": chain.packet,
                    "original": chain.turns[0]["answer"],
                    "changes": [turn["answer"] for turn in chain.turns[1:]],
                    "accepted": chain.answer,
                    "history": chain.history,
                }
                for variant, chain in self.chains.items()
            },
            "proposal_ids": [fingerprint(m) for m in audit["mutations"]],
        }
        label = name + "-repair-audit"
        prompt = (
            (HERE / "audit-repair.md").read_text() + "\n" + json.dumps(material, ensure_ascii=False)
        )
        request = label + "-request"
        requested = (self.work / (request + ".json")).exists()
        answered = (self.work / (label + ".json")).exists()
        require(requested == answered, "Incomplete independent audit. Do not resample.")
        data = {"material": fingerprint(material), "prompt_sha256": digest(prompt.encode())}
        if not requested:
            self.new_stage(request)
            require(self.key is not None, "Missing independent repair audit request")
            # Only one process may start the new reviewer, even on a concurrent run.
            ticket = sign({"stage": request, **data}, self.key, sessions.ROLE)
            save(self.work / (request + ".json"), ticket, exclusive=True)
        ticket = self.evidence(request, data)
        response = self.review(label, prompt, parent=fingerprint(ticket))
        self.keep(label, response)
        checks = response["payload"]["answer"]
        require(
            isinstance(checks, dict) and set(checks) == set(required),
            "Incomplete independent repair audit",
        )
        for key, row in checks.items():
            require(
                isinstance(row, dict)
                and row.get("status") == "match"
                and isinstance(row.get("evidence"), str)
                and row["evidence"].strip(),
                f"Independent repair audit did not confirm {key}",
            )
        earlier = [
            issue
            for record in self.chains["original"].history
            for issue in record["failure"]["issues"]
            if issue["kind"] == "numerical"
        ]
        return {
            "stages": dict(self.stages),
            "checks": checks,
            "original_observations": original["machine"],
            "failed_observations": earlier,
        }
