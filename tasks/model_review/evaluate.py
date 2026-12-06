"""Deterministic comparisons of frozen reconstructions and translated Markdown cases."""

import math
import re

from catalog_paths import english_path
from check_models import sections
from status import visible_lines

from .packet import cited_works, packet, public_rows


def require(condition, message):
    if not condition:
        raise ValueError(message)


def words(value):
    return isinstance(value, str) and bool(value.strip())


def validate_plan(doc, cases, *, archived=False):
    rows = public_rows(doc, archived=archived)
    covered, boundaries, hidden = set(), set(), set()
    public_inputs, hidden_inputs = [], []
    for case in cases:
        req = case["input"]
        n, b = req["n"], req["boundary"]
        require(
            type(n) is int
            and n > 0
            and words(b)
            and isinstance(req["parameters"], dict),
            "无效的尺寸、边界或参数",
        )
        require(words(case["reason"]), "请说明用例及参数取值的依据")
        if case["kind"] == "hidden":
            hidden.add(b)
            hidden_inputs.append(req)
            continue
        require(case["kind"] in {"exact", "sampled"}, "公开用例标记 exact 或 sampled")
        line = case["line"]
        require(line in rows, f"第 {line} 行不是测试用例表的数据行")
        row = rows[line]
        require(b in re.findall(r"`([^`]+)`", row[0]), f"第 {line} 行边界不符")
        size = row[1].strip(" $")
        if size.isdecimal():
            require(n == int(size), f"第 {line} 行尺寸不符")
        require(case["document_row"] == row, f"第 {line} 行转录与文档内容不符")
        # Only a row that states a domain leaves the point of evaluation to the auditor.
        require(
            archived or case["kind"] == "exact" or row[2].strip().startswith("Any"),
            f"第 {line} 行给定了参数取值，须按该取值复算并标 exact；"
            "只有参数格以 Any 开头的符号行可以代值并标 sampled",
        )
        require(
            isinstance(case["select"], list) and len(case["select"]) <= 2,
            "select 使用 []、[列基矢] 或 [行基矢, 列基矢]",
        )
        validate_basis(case["basis"])
        require(all(s in case["basis"] for s in case["select"]), "输入基矢未列入基")
        covered.add(line)
        boundaries.add(b)
        public_inputs.append(req)
    require(covered and covered == rows.keys(), "每一行公开算例都必须复算")
    require(hidden == boundaries, "每种边界须有隐藏全矩阵用例")
    require(
        not any(req in public_inputs for req in hidden_inputs), "隐藏输入与公开输入重复"
    )


def validate_basis(basis):
    require(
        isinstance(basis, list)
        and all(words(s) for s in basis)
        and len(set(basis)) == len(basis),
        "有序基缺失或含重复基矢",
    )


def scalar(value):
    if type(value) in (int, float):
        value = [value, 0]
    require(
        isinstance(value, list)
        and len(value) == 2
        and all(
            type(x) is int or (type(x) is float and math.isfinite(x)) for x in value
        ),
        "矩阵元必须为有限实数或 [实部, 虚部]",
    )
    return tuple(value)


def output(data):
    basis, matrix = data["basis"], data["matrix"]
    validate_basis(basis)
    require(isinstance(matrix, list) and len(matrix) == len(basis), "矩阵行数与基不符")
    for row in matrix:
        require(isinstance(row, list) and len(row) == len(basis), "矩阵列数与基不符")
        for value in row:
            scalar(value)
    return basis, matrix


def difference(actual, expected, depth, exact, index=()):
    if depth:
        if not isinstance(expected, list) or len(actual) != len(expected):
            return {
                "index": list(index),
                "reason": "shape",
                "expected": expected,
                "actual": actual,
            }
        for i, (left, right) in enumerate(zip(actual, expected)):
            mismatch = difference(left, right, depth - 1, exact, (*index, i))
            if mismatch:
                return mismatch
        return None
    a, b = scalar(actual), scalar(expected)
    equal = all(
        x == y
        if exact or (type(x) is int and type(y) is int)
        else math.isclose(x, y, rel_tol=1e-10, abs_tol=1e-12)
        for x, y in zip(a, b)
    )
    if not equal:
        return {"index": list(index), "expected": expected, "actual": actual}
    return None


def compare(case, pair):
    require(len(pair) == 2, "需要两份独立输出")
    results = [output(value) for value in pair]
    (basis, left), (other, right) = results
    cross = (
        {"reason": "basis", "a": basis, "b": other}
        if basis != other
        else difference(left, right, 2, False)
    )
    public = []
    if case["kind"] != "hidden":
        for names, matrix in results:
            if names != case["basis"]:
                public.append(
                    {"reason": "basis", "expected": case["basis"], "actual": names}
                )
                continue
            select = case["select"]
            value = matrix
            if len(select) == 1:
                value = [row[names.index(select[0])] for row in matrix]
            elif len(select) == 2:
                value = matrix[names.index(select[0])][names.index(select[1])]
            public.append(
                difference(
                    value, case["expected"], 2 - len(select), case["kind"] == "exact"
                )
            )
    return {"cross": cross, "public": public}


CHECKS = {"range", "boundary", "symbols", "quantifiers"}
MAP = {"parameters", "sign", "normalization", "indexing", "boundaries", "sizes"}


def adjudicate(doc, runs, audit, fixes, manual, *, material=None):
    findings = {
        f"{run['session']}:{i}": item
        for run in runs
        for i, item in enumerate(run["ambiguities"], 1)
    }
    decisions = audit.get("adjudications", {})
    require(
        isinstance(decisions, dict) and decisions.keys() == findings.keys(),
        "须逐条裁决所有冻结发现，不得缺项或多项",
    )
    require("dispute" not in audit, "请将作者异议记录在具体发现上")
    if not findings:
        return "clear"
    if material is None:
        material = packet(doc.parents[2], english_path(doc).stem)
    statuses = set()
    for key in findings:
        ruling = decisions[key]
        status = ruling["status"]
        require(
            status in {"confirmed", "excluded", "equivalent", "unclear"},
            f"{key}：无效的歧义裁决",
        )
        quote = ruling["quote"]
        require(
            words(quote) and quote in material and words(ruling["reason"]),
            f"{key}：需要盲审材料中的逐字引文和逐项推导",
        )
        if status == "confirmed":
            require(words(ruling.get("witness")), f"{key}：缺少区分可行读法的具体例子")
        if "dispute" in ruling:
            require(words(ruling["dispute"]), f"{key}：作者异议缺少理由")
            manual.append(f"{key}：作者对裁决有异议")
        elif status == "confirmed":
            fixes.append(f"{key}：原文允许不同的重建")
        elif status == "unclear":
            manual.append(f"{key}：读法待核实")
        statuses.add(status)
    if "confirmed" in statuses:
        return "confirmed"
    return "unclear" if "unclear" in statuses else "resolved"


def auditor(runs, audit, *, required):
    """The audit comes from a third session, distinct from both blind sessions.

    Receipts signed before the session was recorded carry only the model.  The
    runner requires the session when it issues a receipt, and CI requires it of
    every receipt that a change adds or rewrites.
    """
    if not required and "reviewer_session" not in audit:
        return
    session = audit.get("reviewer_session")
    require(words(session), "缺少揭题后审核的会话标识")
    require(
        all(run["session"] != session for run in runs),
        "揭题后审核须使用两个盲审会话之外的第三个会话",
    )


def verdict(
    doc, runs, audit, outputs, *, archived=False, material=None, session=False
):
    """Derive the decision from evidence, both at issue time and at verification."""
    require(
        len(runs) == 2 and runs[0]["session"] != runs[1]["session"],
        "必须使用两个独立会话",
    )
    manual, fixes = [], []
    require(words(audit["reviewer_model"]), "缺少复核所用模型")
    auditor(runs, audit, required=session)
    for run in runs:
        require(
            all(words(run[k]) for k in ("session", "model", "code")),
            "缺少重建代码或会话元数据",
        )
        items = run["ambiguities"]
        require(isinstance(items, list), "缺少歧义清单")
        for item in items:
            require(
                words(item["location"])
                and words(item["impact"])
                and isinstance(item["readings"], list)
                and len(item["readings"]) >= 2
                and all(words(s) for s in item["readings"]),
                "歧义需要位置、读法及影响",
            )
    if archived:
        found = any(run["ambiguities"] for run in runs)
        ambiguity_status = "found" if found else "clear"
        if found:
            fixes.append("重建需要猜测")
    else:
        ambiguity_status = adjudicate(doc, runs, audit, fixes, manual, material=material)
    consistency = audit["consistency"]
    require(set(consistency) == CHECKS, "内部一致性须覆盖跨度、边界、符号和量词")
    for key, issue in consistency.items():
        require(
            issue["status"] in {"match", "mismatch"} and words(issue["evidence"]),
            "缺少一致性依据",
        )
        if issue["status"] == "mismatch":
            fixes.append("内部不一致：" + key)
    sources = audit["sources"]
    require(isinstance(sources, list) and sources, "缺少文献对照")
    doc_sections = {
        title: "\n".join(body)
        for _, title, body in sections(list(visible_lines(doc.read_text())))
    }
    # A work is cited by its key in the literature library, and each cited work is compared.
    cited = cited_works(doc)
    accounted = set()
    for src in sources:
        status = src["status"]
        require(
            status in {"match", "mismatch", "unavailable", "original"}
            and words(src["evidence"]),
            "文献核对缺少状态或依据",
        )
        if status != "original":
            require(words(src["locator"]), "缺少文献定位")
            require(
                src.get("reference") in cited,
                "核对记录的 reference 须为文档所引文献的文献库键名",
            )
            accounted.add(src["reference"])
        if status in {"match", "mismatch"}:
            require(
                set(src["mapping"]) == MAP
                and all(words(v) for v in src["mapping"].values()),
                "文献对应关系不全",
            )
        if status != "match":
            manual.append("文献：" + status)
    require(cited == accounted, "文档所引文献与核对记录未一一对应")
    if ("特殊边界" if archived else "Special boundaries") in doc_sections:
        manual.append("模型自定义边界")
    cases = audit["cases"]
    validate_plan(doc, cases, archived=archived)
    require(len(outputs) == len(cases), "缺少实际运行结果")
    comparisons = [compare(case, pair) for case, pair in zip(cases, outputs)]
    different = any(c["cross"] for c in comparisons)
    wrong = any(any(c["public"]) for c in comparisons)
    if different:
        manual.append("两次重建不一致")
    if wrong:
        fixes.append("公开算例不符")
    # Disagreement always receives investigation; a failed public row still blocks approval.
    decision = "human" if manual else ("revise" if fixes else "pass")
    checks = {
        "reconstruction": "mismatch" if wrong or different else "match",
        "ambiguities": ambiguity_status,
        "consistency": "mismatch"
        if any(item["status"] == "mismatch" for item in consistency.values())
        else "match",
        "sources": [source["status"] for source in sources],
    }
    return {
        "decision": decision,
        "checks": checks,
        "manual": manual,
        "fixes": fixes,
        "comparisons": comparisons,
    }
