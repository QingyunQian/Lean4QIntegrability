"""Record a fresh, tool-free review in an empty directory, or resume its frozen blind phase."""

import json
import subprocess
import tempfile
from pathlib import Path

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import read, save

ROLE = "lean-review"
REVIEWER = "gpt-6.2-astra"


def answer(work, label, prompt, key, *, parent, resume=None):
    target = work / (label + ".json")
    require(not target.exists(), f"Stage already frozen: {label}")
    with tempfile.TemporaryDirectory(prefix="blind-session-") as folder:
        result = Path(folder, "answer.json")
        args = ["codex", "exec"]
        if resume:
            args += ["resume", resume]
        else:
            args += ["-s", "read-only", "-C", folder]
        args += [
            "--ignore-user-config",
            "--skip-git-repo-check",
            "--json",
            "-m",
            REVIEWER,
            "-o",
            str(result),
            "-",
        ]
        run = subprocess.run(
            args,
            cwd=folder,
            input=prompt,
            text=True,
            capture_output=True,
            timeout=600,
            check=False,
        )
        require(
            run.returncode == 0, f"{label}: {run.stderr[-1200:]} {run.stdout[-600:]}"
        )
        events = [json.loads(row) for row in run.stdout.splitlines() if row.strip()]
        for event in events:
            if "item" in event:
                require(
                    event["item"]["type"] in ("reasoning", "agent_message"),
                    "Reviewer used an external tool",
                )
        require(events[-1]["type"] == "turn.completed", "Incomplete review turn")
        session = next(e["thread_id"] for e in events if e["type"] == "thread.started")
        if resume:
            require(resume == session, "Probe answers came from a different session")
        payload = {
            "stage": label,
            "parent": parent,
            "prompt_sha256": digest(prompt.encode()),
            "model": REVIEWER,
            "session": session,
            "answer": read(result),
        }
    if parent is None:
        del payload["parent"]
    envelope = sign(payload, key, ROLE)
    save(target, envelope, exclusive=True)
    return envelope
