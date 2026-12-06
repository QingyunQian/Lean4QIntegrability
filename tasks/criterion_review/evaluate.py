"""Validate and compare the evidence. Semantic judgements belong to the reviewers."""

import re

from model_review.evaluate import require, words
from model_review.packet import digest
from model_review.signatures import canonical

from .packet import cases, source_items

IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
REFERENCE = re.compile(r"@([A-Za-z][A-Za-z0-9_]*)")
PREDICATES = ("applicable", "property")
EQUIVALENCE_REVIEWER = "gpt-6.2-astra"


def fields(obj, *names):
    require(
        isinstance(obj, dict) and all(words(obj.get(k)) for k in names),
        "缺少非空文本字段 " + ", ".join(names),
    )


def shape(node, bound=()):
    """Alpha-normalize binders at their lexical scope. Atom meanings are audited separately."""
    op = node["op"]

    def normalize(text):
        require(words(text), "节点缺少表达式")

        def substitute(match):
            name = match[1]
            require(name in bound, f"变量 @{name} 在此处未绑定")
            return f"@{bound.index(name)}"

        return REFERENCE.sub(substitute, text.strip())

    if op in ("given", "forall", "exists"):
        name = node["name"]
        require(
            isinstance(name, str) and IDENT.fullmatch(name) and name not in bound,
            "同一作用域内的量词须使用不同的变量名",
        )
        deps = node["depends"]
        require(
            isinstance(deps, list)
            and all(x in bound for x in deps)
            and len(set(deps)) == len(deps),
            "依赖只能引用本作用域左侧已绑定的量",
        )
        return [
            op,
            normalize(node["domain"]),
            sorted(bound.index(x) for x in deps),
            shape(node["body"], (*bound, name)),
        ]
    if op == "atom":
        normalize(node["text"])
        return ["atom"]
    args = node["args"]
    require(
        isinstance(args, list) and op in ("and", "or", "implies", "not"), "未知逻辑节点"
    )
    require(
        (op in ("and", "or") and len(args) >= 2)
        or (op == "implies" and len(args) == 2)
        or (op == "not" and len(args) == 1),
        "逻辑节点的子句数目有误",
    )
    return [op, *[shape(arg, bound) for arg in args]]


def structure_differences(left, right, path):
    """Keep the first unaligned subtree intact so its clauses can be compared together."""
    if left == right:
        return
    if left[0] != right[0] or len(left) != len(right):
        yield path, {"left": left, "right": right}
    elif left[0] in ("given", "forall", "exists"):
        for index, field in ((1, "domain"), (2, "depends")):
            if left[index] != right[index]:
                yield f"{path}.{field}", {"left": left[index], "right": right[index]}
        yield from structure_differences(left[3], right[3], f"{path}.body")
    else:
        for i, (a, b) in enumerate(zip(left[1:], right[1:])):
            yield from structure_differences(a, b, f"{path}.args[{i}]")


def compare(runs):
    comparison = {}
    for pred in PREDICATES:
        left, right = [shape(run["answer"][pred]) for run in runs]
        comparison[pred] = {
            "same_structure": left == right,
            "left": left,
            "right": right,
            "differences": dict(structure_differences(left, right, f"structure:{pred}")),
        }
    return comparison


def validate_answer(source, answer):
    for pred in PREDICATES:
        shape(answer[pred])
    fields(answer, "negation")
    probes = answer["probes"]
    require(
        set(probes) == {"contrast", *cases(source)}, "区分用例和每个公开情形都须作答"
    )
    for probe in probes.values():
        fields(probe, "situation", "answer", "reason")
    fields(probes["contrast"], "alternative")
    ambiguities = answer["ambiguities"]
    require(isinstance(ambiguities, list), "歧义须逐项列出")
    for issue in ambiguities:
        fields(issue, "location", "reading_a", "reading_b", "impact")


def checks_required(source, runs, impact):
    ids = [
        "applicable",
        "property",
        "negation",
        "scope",
        "symbols",
        "uniformity",
        "label",
    ]
    # A criterion that is new on the baseline has no earlier statement to compare.
    if impact["previous"] is not None:
        ids.append("change")
    for comparison in compare(runs).values():
        ids.extend(comparison["differences"])
    for i, run in enumerate(runs, 1):
        ids.extend(f"probe:{i}:{key}" for key in ["contrast", *cases(source)])
        ids.extend(
            f"ambiguity:{i}:{j}"
            for j in range(1, len(run["answer"]["ambiguities"]) + 1)
        )
    ids.extend("task:" + key for key in impact["registrations"])
    return ids


def review_id(identity, runs, impact):
    return digest(canonical({"binding": identity, "runs": runs, "impact": impact}))


def verdict(source, identity, runs, impact, audit, library):
    require(
        len(runs) == 2 and runs[0]["session"] != runs[1]["session"],
        "需要两个独立盲审会话",
    )
    for run in runs:
        fields(run, "session", "model")
        validate_answer(source, run["answer"])
    fields(audit, "session", "model")
    require(
        all(run["session"] != audit["session"] for run in runs), "揭题须使用第三个会话"
    )
    require(audit["review_id"] == review_id(identity, runs, impact), "揭题材料已变化")
    fixes, manual = [], []
    checks = audit["checks"]
    required = set(checks_required(source, runs, impact))
    # Receipts issued before a new entry was excused from `change` still answer it.
    # The answer is judged like every other item.
    allowed = required | {"change"}
    require(
        isinstance(checks, dict) and required <= set(checks) <= allowed,
        f"审核项目不符，缺少 {sorted(required - set(checks))}，多余 {sorted(set(checks) - allowed)}",
    )
    for key, finding in checks.items():
        fields(finding, "location", "evidence")
        status = finding["status"]
        require(status in ("match", "different", "error", "unclear"), f"{key} 的审核状态无效")
        if key.startswith("structure:") and status == "match":
            if audit["model"] == EQUIVALENCE_REVIEWER:
                fields(finding, "left_to_right", "right_to_left")
            else:
                manual.append(f"{key} 的结构等价性须由 {EQUIVALENCE_REVIEWER} 或人工裁决")
        if status != "match":
            (fixes if status == "error" else manual).append(
                f"{key} · {finding['evidence']}"
            )

    sources = source_items(source, library)
    require(sources and set(audit["sources"]) == set(sources), "来源须逐条覆盖")
    for key, item in audit["sources"].items():
        fields(item, "evidence")
        status = item["status"]
        require(
            status in ("match", "error", "unavailable", "unexplained", "original"),
            "来源结论无效",
        )
        if status in ("match", "error", "unexplained"):
            # A paragraph that cites no entry of the library names what was compared.
            fields(item, "locator", *(() if sources[key]["reference"] else ("citation",)))
            fields(
                item["mapping"],
                "quantifiers",
                "boundaries",
                "sizes",
                "normalization",
                "label",
            )
        if status != "match":
            (fixes if status == "error" else manual).append(
                f"{key} · {item['evidence']}"
            )
    decision = "revise" if fixes else "human" if manual else "pass"
    return {"decision": decision, "fixes": fixes, "manual": manual}
