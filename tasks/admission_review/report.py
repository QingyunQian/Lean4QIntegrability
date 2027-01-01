"""Render one signed Markdown document for both review and publication."""

import re
from pathlib import PurePosixPath
from urllib.parse import urlsplit

from catalog_paths import english_path
from model_review.evaluate import require, words

LEVELS = ("收录前必须解决", "建议改进", "后续研究", "无")
EVIDENCE = {
    "Lean 已验证": "🟢",
    "文献证明": "🔵",
    "GPT 独立推导": "🟣",
    "数值证据": "🟡",
    "猜想或未知": "⚪",
}


def options(kind):
    alternative = (
        ("与已有模型合并", "作为已有模型的子域收录")
        if kind == "model"
        else ("与已有判据合并", "作为知识库定理收录")
    )
    return (
        "按原文收录",
        "修改后收录",
        "推广后收录",
        *alternative,
        "暂缓收录",
        "不建议收录",
    )


LINK = re.compile(r"\]\(([^()\s]+)\)")
BASE = "../../../"  # catalog/admissions/<models or criteria>/


def safe(text):
    """Only the renderer creates HTML and images are never embedded in a review."""
    text = re.sub(r"<(?=[/!?a-zA-Z])", "&lt;", text)
    return text.replace("@", "＠").replace("![", "！[")


def cell(text):
    return re.sub(r"(?<!\\)\|", r"\\|", " ".join(text.splitlines()))


def external(url):
    parts = urlsplit(url)
    return (
        parts.scheme in ("https", "http")
        and bool(parts.hostname)
        and not re.search(r"\s", url)
    )


class References:
    def __init__(self, rows, root, *, language="zh"):
        self.root = root
        self.relations = {}
        self.links, self.verified = {}, {}
        for row in rows:
            if row.get("id"):
                self.links[row["id"]] = row["spec"]
                for condition in row.get("subdomains", {}):
                    self.links[f"{row['id']}.{condition}"] = row["spec"]
            key = row.get("target")
            if row.get("relation"):
                links = self.relations.setdefault(row["relation"], {})
                path = english_path(PurePosixPath(row["document"]))
                if language == "zh":
                    path = path.with_suffix(".zh.md")
                links[row["boundary"]] = str(path)
                if key:
                    self.links[key] = str(path)
            if not key:
                continue
            if row.get("stage") == "verified" and row.get("receipt"):
                self.verified[key] = row["receipt"]
            if not row.get("relation"):
                self.links[key] = self.verified.get(key) or row.get("registry")

    def cite(self, key, *, verified=False):
        if not verified and key in self.relations:
            links = self.relations[key]
            if len(set(links.values())) == 1:
                return f"[`{key}`]({BASE}{next(iter(links.values()))})"
            return f"`{key}` " + " · ".join(
                f"[`{boundary}`]({BASE}{path})" for boundary, path in sorted(links.items())
            )
        sources = self.verified if verified else self.links
        require(
            key in sources,
            f"清单中无此{'已验收命题' if verified else '条目或命题'}：{key}",
        )
        path = sources[key]
        return f"[`{key}`]({BASE}{path})" if path else f"`{key}`"

    def link(self, match):
        url = match[1]
        if external(url) or url.startswith("#"):
            return match[0]
        path, marker, fragment = url.partition("#")
        path = PurePosixPath(path.removeprefix(BASE).removeprefix("/"))
        require(
            not path.is_absolute() and ".." not in path.parts, f"链接越出仓库：{url}"
        )
        require(
            str(path) in self.verified.values()
            or (
                self.root is not None
                and str(path) != "PROJECT_STATUS.jsonl"
                and (self.root / path).is_file()
            ),
            f"仓库链接无效：{url}",
        )
        return f"]({BASE}{path}{marker}{fragment})"

    def text(self, value):
        require(words(value), "报告包含空白字段")
        return LINK.sub(self.link, safe(value.strip()))

    def evidence(self, item):
        kind, source, locator = (item[k] for k in ("kind", "source", "locator"))
        require(kind in EVIDENCE, "证据类型无效")
        if kind == "Lean 已验证":
            ref = self.cite(source, verified=True)
        elif kind == "文献证明":
            require(
                external(source)
                and words(locator)
                and re.search(
                    r"\d|第[一二三四五六七八九十]+[章节]|[定引]理|附录|引言|摘要|theorem|appendix|abstract|main result|(?:§+|sec(?:tion)?s?\.?)\s*[ivxlcdm]+",
                    locator,
                    re.IGNORECASE,
                ),
                "文献证明需要原文链接和具体定位",
            )
            ref = f"[{self.text(locator)}]({safe(source)})"
        else:
            ref = self.text(f"{source} {locator}") if source or locator else ""
        return (
            f"- {EVIDENCE[kind]} **{kind}** {self.text(item['claim'])} {ref}".rstrip()
        )


def render(kind, name, answer, topics, metadata, rows, root):
    refs = References(rows, root)
    advice, summary = answer["recommendation"], answer["summary"]
    blockers, questions = answer["blockers"], answer["questions"]
    require(advice in options(kind), "无效的收录建议")
    require(
        isinstance(blockers, list)
        and isinstance(questions, list)
        and len(questions) <= 3,
        "待裁决事项最多三项",
    )
    require(
        len("".join([advice, summary, *blockers, *questions])) <= 500,
        "审核摘要合计不得超过 500 字",
    )
    require(advice != "修改后收录" or blockers, "修改后收录须列出收录前必须解决的问题")
    require(
        advice != "按原文收录" or not blockers, "仍有必须解决的问题，不能建议按原文收录"
    )
    label = "模型" if kind == "model" else "判据"
    parts = [
        f"# {label}收录评估 · `{name}`",
        f"> {metadata} · GPT 建议仅供参考，由审核人决定是否收录。",
        f"## {advice}",
        refs.text(summary),
    ]
    for title, items, fallback in (
        ("收录前必须解决", blockers, "无"),
        ("待审核人裁决", questions, "无须额外裁决"),
    ):
        body = "\n".join("- " + refs.text(v) for v in items)
        parts.append(f"**{title}**\n\n{body or fallback}")

    assessment = answer["assessment"]
    require(set(assessment) == set(topics), "收录评估项目不完整")
    table = ["| 评估项目 | 结论 | 建议类别 | 建议 |", "|---|---|---|---|"]
    details = []
    for topic in topics:
        row = assessment[topic]
        level = row["level"]
        require(level in LEVELS, "无效的建议类别")
        require(level != LEVELS[0] or blockers, "必要修改须在摘要列明")
        finding, action = (cell(refs.text(row[k])) for k in ("finding", "action"))
        table.append(f"| {topic} | {finding} | {level} | {action} |")
        details.extend([f"### {topic}", refs.text(row["details"])])
        require(
            isinstance(row["evidence"], list) and row["evidence"],
            f"{topic} 缺少证据或未知标记",
        )
        details.append("\n".join(refs.evidence(e) for e in row["evidence"]))
        if row["ids"]:
            details.append(
                "库内依据　"
                + " · ".join(refs.cite(key) for key in dict.fromkeys(row["ids"]))
            )

    parts.extend(
        [
            "## 逐项评估",
            "\n".join(table),
            "<details><summary>详细论证与文献依据</summary>",
            *details,
            "</details>",
        ]
    )
    research = answer["research"]
    if research:
        table = [
            "| 建议研究的命题 | 已有证据 | 库内现状 | 研究价值 | 优先级 |",
            "|---|---|---|---|---|",
        ]
        for row in research:
            require(row["priority"] in ("高", "中", "低"), "研究优先级无效")
            cells = [
                cell(refs.text(row[k]))
                for k in ("proposition", "evidence", "status", "value", "priority")
            ]
            table.append("| " + " | ".join(cells) + " |")
        parts.extend(
            [
                "<details><summary>后续研究建议（不影响收录，不自动登记）</summary>",
                "\n".join(table),
                "</details>",
            ]
        )
    else:
        parts.append("**后续研究建议**　无")
    return "\n\n".join(parts) + "\n"
