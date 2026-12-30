"""Typecheck independent analytic entries before freezing the first well-typed answer.

Only separation boundaries use this protocol. Every turn is immutable. No model
implementation, submitted proof, sample value or raw compiler message enters the
feedback loop. The ordinary proof of equivalence still runs after the freeze.
"""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from model_review.evaluate import require
from model_review.packet import digest

from . import checks, packet, physical, registry
from .pipeline import fingerprint

MAX_TURNS = 4
LIBRARY = Path(__file__).with_name("MatrixReference.lean")

# This is a small expression language, not a general Lean file. Only the fixed
# names below, local variables and the public data projections are in scope.
MATH = """
Real.log Real.sqrt Real.exp Real.sinh Real.cosh Real.sin Real.cos Complex.I
Complex.ofReal Matrix Matrix.of Matrix.transpose Matrix.conjTranspose Fin
CFC.sqrt CFC.log NormedSpace.exp ReviewMatrix.evolve deriv star
Blockade.Basis Blockade.Phys Blockade.flip Blockade.evenFlips Blockade.oddFlips
Blockade.occupation Blockade.totalOccupation Blockade.pxp Blockade.chirality
Blockade.vacancy Blockade.spinZ .periodic
""".split()
NUMERIC = {"ℕ", "Even", "Odd", "True", "False"}
TOKEN = re.compile(
    r"\.[a-zA-Z]+|[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*|[0-9]+|"
    r":=|=>|⁻¹|[ ()+*/^:;=<>ℂℕℝ∧∨¬≠≤≥→↔↑•∣-]"
)
INSTRUCTIONS = """
Use pure expressions, without tactics, holes, commands or comments. Write each
term on a single line. Use single-letter variables with optional digits and local
definitions 'let A := ...; ...' or 'let F := fun (x : ℝ) => ...; ...'.
Work directly in the legal complex matrix basis. For each model_entry_i the
constants ReviewMatrix.rowi and ReviewMatrix.coli (replace i by its number)
are its two supplied legal words of type Blockade.Basis .periodic n.
Use them directly to index a matrix. All physical matrices are
Blockade.Phys .periodic n, i.e. square complex matrices indexed by those words.
Use Matrix.of for a matrix constructed from a function. Do not enumerate a
larger space or replace exact operations by numerical or limiting algorithms.

The following general mathematical vocabulary is available. All choices of
operands, coefficients, orders, signs and evaluation points are yours.
Blockade.evenFlips n and Blockade.oddFlips n sum the compressed flips on the
respective site parities, counted from zero. Blockade.flip .periodic j is
the compressed flip at j. Blockade.totalOccupation .periodic n counts ones.
Use NormedSpace.exp for a matrix exponential, CFC.sqrt for a positive square
root, CFC.log for a self-adjoint logarithm, star for adjoint, postfix ⁻¹ for
inverse, * for matrix product and • for scalar action. Use real scalars
and explicit types where ambiguous. For a differentiable path F, deriv F x
is its derivative at x. ReviewMatrix.evolve A X t is the endpoint of the
unique solution of Y' = A(u) * Y, Y(0) = X on [0,t], for continuous matrix
coefficients A and t ≥ 0. Supply A : ℝ → Matrix ι ι ℂ, X : Matrix ι ι ℂ
and t : ℝ. This operation does not choose a generator or initial condition.
Use the specification to determine any paths. Available names besides
parameters, local variables and the supplied indices:
""" + " ".join(MATH)


def fields(name):
    names = list(registry.settings(name).FIELDS.values())
    require(names and all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", k) for k in names),
            "Invalid scalar field names")
    return names


def header(name, boundary):
    """Identical operations and physical indices in precheck and proof."""
    lines = [LIBRARY.read_text().rstrip(), "", "namespace ReviewMatrix"]
    for i, (n, row, col) in enumerate(physical.entries(name, boundary), 1):
        for key, word in (("row", row), ("col", col)):
            term = checks.basis_vector(name, boundary, word, n, 2)
            lines.append(f"def {key}{i} : Blockade.Basis .periodic {n} := {term}")
    return "\n".join([*lines, "end ReviewMatrix", ""])


def public_environment(name, boundary):
    # Never import the registered module or interpolate FIELD_TYPES. Only real
    # data fields, not proofs or values from the model, are needed for typing.
    data = "\n".join(f"  {field} : ℝ" for field in fields(name))
    return header(name, boundary) + "\nstructure Parameters where\n" + data + "\n"


def expression(term, key, projections):
    """Reject code outside the public arithmetic fragment before invoking Lean."""
    sizes = key == "allowed_sizes"
    opening = "fun (N : ℕ) =>" if sizes else "fun (p : Parameters) =>"
    if not isinstance(term, str) or not term.startswith(opening) or len(term) > 4096:
        return f"Expected one line starting with {opening}, up to 4096 characters."
    body = term[len(opening):]
    tokens = TOKEN.findall(body)
    if "".join(tokens) != body or "--" in body or "/-" in body or "-/" in body:
        return "Use only the stated single-line expression syntax."
    allowed = NUMERIC | {"N"} if sizes else {
        *MATH, "ℝ", "ℂ", "ℕ", "let", "fun", "p",
        *(f"p.{field}" for field in projections),
        "ReviewMatrix.row" + key.split("_")[-1], "ReviewMatrix.col" + key.split("_")[-1],
    }
    depth = 0
    for token in tokens:
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0:
                return "Unbalanced parentheses."
        elif token[0].isascii() and (token[0].isalpha() or token.startswith(".")):
            if token not in allowed and (sizes or not re.fullmatch("[a-zA-Z][0-9]*", token)):
                return "Use only the listed names and single-letter variables with optional digits."
        elif token.isdecimal() and len(token) > 12:
            return "Numeric literal too long."
    if depth:
        return "Unbalanced parentheses."
    return None


def compile_source(source):
    """Compile stdin in a temporary directory with only Core and dependencies."""
    prefix = packet.command(["lake", "env", "lean", "--print-prefix"]).strip()
    search = packet.command(["lake", "env", "printenv", "LEAN_PATH"]).strip()
    library = (packet.ROOT / ".lake/build/lib/lean").resolve()
    paths = [(packet.ROOT / rel).resolve() for rel in search.split(os.pathsep) if rel]
    with tempfile.TemporaryDirectory(prefix="lean-reference-") as tmp:
        project = Path(tmp) / "Lean4QIntegrability"
        project.mkdir()
        (project / "Core").symlink_to(library / project.name / "Core")
        env = {"HOME": tmp, "LEAN_PATH": os.pathsep.join([tmp, *(str(p) for p in paths if p != library)])}
        result = subprocess.run(
            [str(Path(prefix) / "bin/lean"), "--json", "-j1", "-DwarningAsError=true", "--stdin"],
            cwd=tmp, input=source, text=True, capture_output=True, timeout=120, env=env,
        )
    messages = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errors = [m for m in messages if m["severity"] == "error"]
    require(result.returncode in (0, 1) and (result.returncode == 1) == bool(errors),
            "Reference compiler failed outside the submitted expressions")
    return errors


def diagnostic(message):
    """Feedback is selected from fixed strings. Never forward an excerpt."""
    data = message["data"]
    if "unexpected token" in data or "unexpected identifier" in data:
        return "Lean syntax error."
    if "failed to synthesize" in data:
        return "No instance for this operation. Check scalar types and use Matrix.of for functions."
    if "Invalid field" in data:
        return "Invalid projection. Check the operand type."
    if "mismatch" in data.lower():
        return "Type mismatch. Check argument order, scalar casts and dimensions."
    return "This expression does not elaborate at the required type."


def feedback(name, boundary, answer):
    keys = [*checks.reference_keys(name, boundary), "allowed_sizes"]
    issues, lines = {}, {}
    if not isinstance(answer, dict):
        answer = {}
    if answer.keys() != {*keys, "rationale"} or not (
        isinstance(answer.get("rationale"), str) and answer["rationale"].strip()
    ):
        issues["format"] = "Supply exactly the requested fields and a nonempty rationale."
    source = public_environment(name, boundary)
    projections = fields(name)
    for key in keys:
        term = answer.get(key)
        error = expression(term, key, projections)
        if error:
            issues[key] = error
            continue
        typ = "ℕ → Prop" if key == "allowed_sizes" else "Parameters → ℂ"
        if checks.ignores_binder(term):
            source += checks.UNUSED
        lines[source.count("\n") + 1] = key
        source += f"noncomputable example : {typ} := ({term})\n"
    if lines:
        for m in compile_source(source):
            line = m["pos"]["line"]
            require(line in lines, "Compilation failed in the public reference environment")
            issues.setdefault(lines[line], diagnostic(m))
    return issues


def correction(issues):
    return (
        "No implementation or expected values were consulted. Repair the listed formal "
        "errors only. Preserve the mathematics and all well-typed terms verbatim. "
        "No tools. Return the complete JSON object again.\n"
        + json.dumps(issues, sort_keys=True, ensure_ascii=False)
    )


def freeze(pilot, name, boundary, prompt):
    """Authenticate every turn, including failures, on both issuance and replay."""
    sid = parent = None
    history, fixed = [], {}
    first = digest(prompt.encode())
    root = digest(public_environment(name, boundary).encode())
    existing = {p.stem for p in pilot.work.glob("reference-turn-*.json")}
    frozen = (pilot.work / "reference.json").exists()
    for i in range(1, MAX_TURNS + 1):
        label = f"reference-turn-{i}"
        if label not in existing:
            require(not existing and not frozen, "Missing turn in signed reference history")
        existing.discard(label)
        turn = pilot.review(label, prompt, parent=parent or root, resume=sid)
        body = turn["payload"]
        sid, answer = body["session"], body["answer"]
        issues = feedback(name, boundary, answer)
        # A malformed envelope does not release a term that already elaborated.
        for k in [*checks.reference_keys(name, boundary), "allowed_sizes"]:
            if k in fixed and (not isinstance(answer, dict) or answer.get(k) != fixed[k]):
                issues[k] = "Restore the first well-typed term verbatim."
            elif k not in issues:
                fixed[k] = answer[k]
        parent = fingerprint(turn)
        history.append({"turn": parent, "errors": issues})
        if not issues:
            require(not existing, "Turns after the first well-typed reference")
            return pilot.record("reference", {
                "stage": "reference", "prompt_sha256": first, "model": body["model"],
                "session": sid, "answer": answer, "environment": root, "history": history,
            })
        prompt = correction(issues)
    raise ValueError("Reference correction limit reached. Preserve the signed turns for review.")
