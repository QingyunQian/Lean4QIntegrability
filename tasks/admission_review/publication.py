"""Show only signed reports for the current PR, without executing any PR code."""

import base64
import hashlib
import json
import re
import urllib.error

import review_admission

from . import report, runner

PATH = re.compile(
    r"catalog/admissions/((?:models|criteria)/[a-z][a-z0-9_]*)(?:\.human)?\.(?:json|md)"
)


def contents(call, repository, commit, path):
    data = call("GET", f"/repos/{repository}/contents/{path}", ref=commit)
    if data["type"] != "file" or data["encoding"] != "base64":
        raise ValueError("Expected a regular file with inline contents")
    return base64.b64decode(data["content"])


def reports(call, repository, commit, paths, waiting):
    """The admission job checked all dependencies. Check the signature, document
    and reviewed sections again here with the default branch's verification keys.
    """
    items = {match[1] for path in paths or () if (match := PATH.fullmatch(path))}
    obsolete = {row["item"] for row in waiting if row["reason"] != "approval"}
    found = {}
    for item in sorted(items - obsolete):
        folder, _ = item.split("/")
        kind = next(k for k, directory in runner.FOLDERS.items() if folder == directory)
        prefix = f"catalog/admissions/{item}"
        try:
            envelope = json.loads(contents(call, repository, commit, prefix + ".json"))
            data = contents(call, repository, commit, prefix + ".md")
            page = contents(call, repository, commit, f"catalog/{item}.md").decode()
            current = {
                "item": item,
                "sections_sha256": review_admission.section_hash(kind, page),
            }
            review_admission.verify_bytes(kind, current, envelope, data)
            found[prefix + ".md"] = data.decode()
        except urllib.error.HTTPError as error:
            if error.code != 404:
                raise
        except (
            ValueError,
            KeyError,
            TypeError,
            IndexError,
            AttributeError,
            RecursionError,
        ):
            # Invalid, stale or missing evidence belongs to the admission job.
            continue
    return found


def as_comment(text, site, commit):
    """Promote reviewed file links to immutable URLs. Only allow our two folds."""

    def resolve(match):
        url = match[1]
        if report.external(url) or url.startswith("#"):
            return match[0]
        if not url.startswith(report.BASE) or ".." in url.removeprefix(
            report.BASE
        ).split("/"):
            return "](#)"
        return f"]({site}/blob/{commit}/{url.removeprefix(report.BASE)})"

    text = report.LINK.sub(resolve, text)
    lines = []
    for line in text.splitlines():
        if line == "</details>" or re.fullmatch(
            r"<details><summary>[^<>]+</summary>", line
        ):
            lines.append(line)
        else:
            lines.append(report.safe(line))
    return "\n".join(lines)


def append_reports(body, reports, site, commit, number):
    """Reserve space for every permalink before selecting the level of detail."""
    links = {}
    for path in reports:
        item = path.removeprefix("catalog/admissions/").removesuffix(".md")
        anchor = hashlib.sha256(path.encode()).hexdigest()
        links[path] = (
            f"[完整报告 · {item}]({site}/blob/{commit}/{path})"
            f" · [本次变更]({site}/pull/{number}/files#diff-{anchor})"
            f" · [历史版本]({site}/commits/{commit}/{path})"
        )

    def size(text):
        return len(text.encode("utf-16-le")) // 2

    room = 64000 - size(body) - sum(size(link) + 20 for link in links.values())
    for path, raw in reports.items():
        text = as_comment(raw, site, commit)
        for version in (
            text,
            text.split("<details>", 1)[0],
            text.split("## 逐项评估", 1)[0],
            "",
        ):
            if size(version) <= room:
                break
        body += f"\n---\n\n{version.rstrip()}\n\n{links[path]}\n"
        room -= size(version)
    return body
