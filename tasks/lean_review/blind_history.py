"""Only the signing runner may resume a blind thread. Never publish its transcript."""

import json
import os
import re
from pathlib import Path

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import canonical

from .sessions import REVIEWER

HARNESS = {"type": "harness", "hook": False}
AGENT = {"type": "tool", "namespace": "collaboration"}
ENVIRONMENT = "environments.environment_context"
ORIGINS = {
    ENVIRONMENT: HARNESS,
    "model.base_instructions": HARNESS,
    "host_skills.instructions": {"type": "skills"},
    "permissions.instructions": HARNESS,
    "collaboration_mode.instructions": HARNESS,
    "tools.deferred_namespaces": {"type": "tool", "namespace": "tool_search"},
    "multi_agent.role_instructions": AGENT,
    "multi_agent.mode_instructions": AGENT,
}
DIRECTORY = r"/[\w./-]+/blind-session-[\w-]{8}"
HEADER = re.compile(
    rf"<environment_context>\s*(?:<cwd>(?P<cwd>{DIRECTORY})</cwd>"
    r"\s*<shell>(?:ba|z|fi)?sh</shell>\s*)?<current_date>\d{4}-\d{2}-\d{2}</current_date>"
    r"\s*<timezone>[\w+./-]+</timezone>\s*<filesystem><workspace_roots>"
    rf'<root>(?P<root>{DIRECTORY})</root></workspace_roots><permission_profile type="managed">'
    r'<file_system type="restricted"><entry access="read"><special>:root</special>'
    r"</entry></file_system></permission_profile></filesystem>\s*</environment_context>"
)


def automatic(data, seen, *, environment=False):
    """Only explicit CLI-generated item kinds with matching turn and provenance."""
    meta = data.get("internal_chat_message_metadata_passthrough") or {}
    kinds = meta.get("content_item_kinds", [])
    require(
        meta.get("turn_id")
        and kinds
        and len(kinds) == len(set(kinds)) == len(data["content"])
        and seen.isdisjoint(kinds)
        and all((k == ENVIRONMENT) == environment and k in ORIGINS for k in kinds)
        and all(c.get("type") == "input_text" for c in data["content"])
        and meta.get("content_item_metadata") == [{"provenance": ORIGINS[k]} for k in kinds],
        "Unexpected CLI instructions",
    )
    seen.update(kinds)
    return meta["turn_id"]


def transcript(session):
    """Find exactly the named local CLI thread, without consulting any other conversation."""
    require(re.fullmatch(r"[a-f0-9-]{36}", session), "Invalid blind session ID")
    home = Path(os.environ.get("CODEX_HOME", Path.home() / ".codex"))
    matches = list((home / "sessions").rglob(f"rollout-*-{session}.jsonl"))
    require(len(matches) == 1, "Original blind session unavailable or ambiguous")
    with matches[0].open() as source:
        for line in source:
            yield json.loads(line)


def verify(turns):
    """The tool-free CLI turns must be exactly the signed prompts and answers, in order.

    Run before resuming and after signing each reply. A missing or interrupted
    transcript requires investigation, never substitution of a new session.
    """
    session = turns[0]["session"]
    expected = [(t["prompt_sha256"], canonical(t["answer"])) for t in turns]
    require(all(t["session"] == session for t in turns), "Different blind session")
    history = []
    started = completed = contexts = metadata = 0
    header = 0
    prompt = None
    generated, turn_ids = set(), set()
    cwd = previous = None
    used_turns = set()
    for item in transcript(session):
        kind, data = item["type"], item["payload"]
        if kind == "session_meta":
            metadata += 1
            require(data["id"] == session and data["source"] == "exec", "Wrong CLI session")
        elif kind == "turn_context":
            contexts += 1
            require(
                data["model"] == REVIEWER
                and data["sandbox_policy"]["type"] == "read-only"
                and (not turn_ids or turn_ids == {data.get("turn_id")})
                and (not (cwd or previous) or (cwd or previous) == data.get("cwd")),
                "Wrong blind session settings",
            )
            require(not used_turns.intersection(turn_ids), "Reused blind turn")
            used_turns.update(turn_ids)
            previous = cwd or previous
            generated.clear()
            turn_ids.clear()
            cwd = None
        elif kind == "event_msg":
            started += data.get("type") == "task_started"
            completed += data.get("type") == "task_complete"
        elif kind == "response_item":
            if data["type"] == "configuration_update":
                require(
                    set(data) == {"type", "reasoning"}
                    and set(data["reasoning"]) == {"effort"}
                    and data["reasoning"]["effort"]
                    in ("minimal", "low", "medium", "high", "xhigh"),
                    "Unexpected blind configuration change",
                )
                continue
            if data["type"] == "reasoning":
                continue
            if data.get("role") == "developer":
                require(
                    prompt is None
                    and started == len(history) + 1
                    and header < started
                    and contexts < started,
                    "Unexpected instructions in blind history",
                )
                if data["type"] == "additional_tools":
                    require(
                        started == 1
                        and not generated
                        and set(data) == {"type", "role", "id", "tools"}
                        and re.fullmatch(r"at_[a-f0-9-]{36}", data["id"])
                        and isinstance(data["tools"], list),
                        "Unexpected tools in blind history",
                    )
                    generated.add("additional_tools")
                else:
                    require(data["type"] == "message", "Unexpected developer item")
                    turn_ids.add(automatic(data, generated))
                continue
            require(data["type"] == "message", "Unexpected tool or item in blind history")
            content = data["content"]
            require(len(content) == 1 and "text" in content[0], "Unexpected blind message")
            text = content[0]["text"]
            if data["role"] == "user":
                # The CLI supplies a separate working-directory header on a fresh turn.
                if text.startswith("<environment_context>"):
                    match = HEADER.fullmatch(text)
                    require(
                        prompt is None
                        and started == len(history) + 1
                        and header < started
                        and contexts < started
                        and match,
                        "Unexpected environment message",
                    )
                    turn_ids.add(automatic(data, generated, environment=True))
                    # A resume may omit both unchanged fields. The explicit root
                    # must then agree with both adjacent read-only turn contexts.
                    cwd = match["root"]
                    require(
                        ".." not in Path(cwd).parts
                        and (
                            match["cwd"] == cwd
                            or (
                                match["cwd"] is None
                                and started > 1
                                and contexts == started - 1
                                and completed == contexts
                                and previous == cwd
                            )
                        ),
                        "Unbound blind workspace root",
                    )
                    header = started
                    continue
                require(
                    prompt is None and started == len(history) + 1,
                    "Extra user message in blind history",
                )
                prompt = digest(text.encode())
            else:
                require(data["role"] == "assistant" and prompt, "Unexpected blind response")
                history.append((prompt, canonical(json.loads(text))))
                prompt = None
        else:
            require(
                kind in ("world_state", "token_usage_record"),
                "Unknown blind history item",
            )
    require(
        metadata == 1
        and started == completed == contexts == len(expected)
        and not generated
        and not turn_ids
        and history == expected
        and prompt is None,
        "Blind history differs from signed turns",
    )
