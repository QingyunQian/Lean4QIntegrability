"""Detached OpenSSH signatures. Only public keys are supplied to CI."""

import json
import os
import subprocess
import tempfile
from pathlib import Path

from .evaluate import require

ROLES = {
    "lean-human": ("LEAN_HUMAN_PUBLIC_KEY", "lean-formalization-human"),
    "lean-review": ("LEAN_REVIEW_PUBLIC_KEY", "lean-formalization-review"),
    "review": ("MODEL_REVIEW_PUBLIC_KEY", "model-review"),
    "human": ("MODEL_HUMAN_PUBLIC_KEY", "model-human"),
    "criterion-review": ("CRITERION_REVIEW_PUBLIC_KEY", "criterion-review"),
    "criterion-human": ("CRITERION_HUMAN_PUBLIC_KEY", "criterion-human"),
}


def canonical(data):
    return json.dumps(
        data, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def sign(payload, key, role):
    result = subprocess.run(
        ["ssh-keygen", "-Y", "sign", "-f", str(key), "-n", ROLES[role][1]],
        input=canonical(payload),
        capture_output=True,
        check=True,
    )
    return {"payload": payload, "signature": result.stdout.decode()}


def authenticated(envelope, role):
    key = os.environ.get(ROLES[role][0], "").strip()
    require(key and "\n" not in key, f"需配置可信公钥 {ROLES[role][0]}")
    parts = key.split()
    require(len(parts) >= 2 and parts[0] == "ssh-ed25519", "需要 Ed25519 公钥")
    with tempfile.TemporaryDirectory() as tmp:
        allowed, signature = Path(tmp, "allowed"), Path(tmp, "signature")
        allowed.write_text(f"{role} {parts[0]} {parts[1]}\n")
        signature.write_text(envelope["signature"])
        result = subprocess.run(
            [
                "ssh-keygen",
                "-Y",
                "verify",
                "-I",
                role,
                "-f",
                str(allowed),
                "-n",
                ROLES[role][1],
                "-s",
                str(signature),
            ],
            input=canonical(envelope["payload"]),
            capture_output=True,
            check=False,
        )
        require(result.returncode == 0, f"{role} 回执签名无效")
    return envelope["payload"]
