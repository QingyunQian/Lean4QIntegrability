"""Freeze independent sessions, then evaluate their code in disposable containers."""

import json
import subprocess
import tempfile
import uuid
from contextlib import nullcontext
from pathlib import Path

from .evaluate import require, validate_plan, verdict
from .packet import HERE, binding, digest, document, packet

IMAGE = "python@sha256:c5ba3deef00c7758561a0f03c26f44f10589263d40e732b8748e0d1f38f6dd89"


def frozen_run(root, name, folder, model, session):
    # A frozen reconstruction depends on the blind material alone.
    return {
        "packet_sha256": digest(packet(root, name).encode()),
        "session": session,
        "model": model,
        "code": (folder / "reconstruction.py").read_text(),
        "ambiguities": json.loads((folder / "findings.json").read_text())[
            "ambiguities"
        ],
    }


class ResourceLimit(ValueError):
    """A wall timeout or a container killed within its budget, never a Docker setup error."""

    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


class NumericalProgram(str):
    """Host-selected Lean blind program. Plain JSON strings use the ordinary budget.

    The source still serializes verbatim in the signed audit. Carrying the policy
    with it also reaches the matrix workers without changing global state.
    """

    cpu = "30:40"
    wall = 90

    def __new__(cls, source, observer_factory):
        program = super().__new__(cls, source)
        program.observer_factory = observer_factory
        return program


def execute(code, request, *, observer=None):
    numerical = isinstance(code, NumericalProgram)
    if numerical and observer is None:
        observer = code.observer_factory()
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp, "reconstruction.py")
        script.write_text(code)
        script.chmod(0o444)
        container = "model-review-" + uuid.uuid4().hex
        cmd = [
            "docker",
            "run",
            *([] if observer else ["--rm"]),
            "-i",
            "--name",
            container,
            "--network=none",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--user=65534:65534",
            "--pids-limit=24",
            "--memory=192m",
            "--cpus=1",
            "--ulimit",
            "cpu=" + (NumericalProgram.cpu if numerical else "8:10"),
            "--mount",
            f"type=bind,src={script},dst=/model.py,readonly",
            IMAGE,
            "python",
            "-IB",
            "/model.py",
        ]
        # An observer inspects the stopped container and owns its cleanup. It
        # receives no program, request, stdout or stderr.
        with observer.track(container) if observer else nullcontext():
            try:
                result = subprocess.run(
                    cmd,
                    input=json.dumps(request),
                    text=True,
                    capture_output=True,
                    timeout=NumericalProgram.wall if numerical else 45,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                if observer is None:
                    subprocess.run(
                        ["docker", "rm", "-f", container], capture_output=True, check=False
                    )
                raise ResourceLimit("timeout", "重建执行超时")
            if result.returncode in (137, 152):
                raise ResourceLimit(result.returncode, "重建执行失败：" + result.stderr[-2000:])
            require(result.returncode == 0, "重建执行失败：" + result.stderr[-2000:])
            return json.loads(result.stdout)


def evaluate(root, name, runs, audit, *, prompt_dir=HERE, archived=False):
    identity = binding(root, name, prompt_dir=prompt_dir, archived=archived)
    material = packet(root, name, prompt_dir=prompt_dir, archived=archived)
    packet_hash = digest(material.encode())
    require(
        len(runs) == 2 and runs[0]["session"] != runs[1]["session"],
        "必须冻结两个独立会话",
    )
    require(
        all(run["packet_sha256"] == packet_hash for run in runs),
        "冻结的代码所依据的盲审材料已变化，请重新盲重建",
    )
    doc = document(root, name)
    validate_plan(doc, audit["cases"], archived=archived)
    # The scorer owns the oracle. Each child receives only its code and one JSON input.
    outputs = [
        [execute(run["code"], case["input"]) for run in runs] for case in audit["cases"]
    ]
    # A new receipt names the audit session, so CI can tell it from the blind ones.
    result = verdict(
        doc, runs, audit, outputs, archived=archived, material=material, session=True
    )
    require(
        binding(root, name, prompt_dir=prompt_dir, archived=archived) == identity,
        "检查期间输入已发生变化",
    )
    return {
        "binding": identity,
        "runtime": IMAGE,
        "runs": runs,
        "audit": audit,
        "outputs": outputs,
        "result": result,
    }
