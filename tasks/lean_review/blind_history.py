"""Only the signing runner may resume a blind thread. Never publish its transcript."""

import json
import os
import re
from pathlib import Path

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import canonical

from .sessions import REVIEWER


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
    history = []
    started = completed = contexts = metadata = 0
    header = 0
    prompt = None
    for item in transcript(session):
        kind, data = item["type"], item["payload"]
        if kind == "session_meta":
            metadata += 1
            require(data["id"] == session and data["source"] == "exec", "Wrong CLI session")
        elif kind == "turn_context":
            contexts += 1
            require(
                data["model"] == REVIEWER and data["sandbox_policy"]["type"] == "read-only",
                "Wrong blind session settings",
            )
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
            if data.get("role") == "developer" and data["type"] in ("message", "additional_tools"):
                require(
                    prompt is None and started == len(history) + 1,
                    "Unexpected instructions in blind history",
                )
                continue
            require(data["type"] == "message", "Unexpected tool or item in blind history")
            content = data["content"]
            require(len(content) == 1 and "text" in content[0], "Unexpected blind message")
            text = content[0]["text"]
            if data["role"] == "user":
                # The CLI supplies a separate working-directory header on a fresh turn.
                if text.startswith("<environment_context>") and text.endswith(
                    "</environment_context>"
                ):
                    require(
                        prompt is None
                        and started == len(history) + 1
                        and header < started
                        and "<cwd>" in text
                        and "blind-session-" in text,
                        "Unexpected environment message",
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
            require(kind in ("world_state", "token_usage_record"), "Unknown blind history item")
    require(
        metadata == 1
        and started == completed == contexts == len(expected)
        and history == expected
        and prompt is None,
        "Blind history differs from signed turns",
    )
