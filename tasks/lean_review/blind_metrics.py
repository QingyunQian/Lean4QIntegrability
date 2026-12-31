"""Host-side diagnostics for one blind screening request. No data enters the container."""

import http.client
import json
import os
import re
import socket
import subprocess
import threading
import time
from contextlib import contextmanager

from model_review.runner import ResourceLimit

ERRORS = (
    OSError,
    ValueError,
    KeyError,
    TypeError,
    subprocess.SubprocessError,
    http.client.HTTPException,
)


def docker(*args):
    result = subprocess.run(
        ["docker", *args], text=True, capture_output=True, timeout=5, check=True
    )
    return result.stdout.strip()


def engine_socket():
    host = os.environ.get("DOCKER_HOST")
    if not host or os.environ.get("DOCKER_CONTEXT"):
        host = docker("context", "inspect", "--format", "{{.Endpoints.docker.Host}}")
    # No remote connections or permission changes for diagnostics.
    return host[7:] if host.startswith("unix:///") else None


def stats(path, container):
    """Read only the named container's counters from the active local Docker daemon."""
    client = http.client.HTTPConnection("localhost", timeout=1)
    with socket.socket(socket.AF_UNIX) as stream:
        stream.settimeout(1)
        stream.connect(path)
        client.sock = stream
        try:
            client.request("GET", f"/containers/{container}/stats?stream=false&one-shot=true")
            response = client.getresponse()
            return json.load(response) if response.status == 200 else {}
        finally:
            client.close()


def maximum(row, field, value):
    if type(value) is int and value > 0:
        row[field] = max(row[field] or 0, value)


def sample(container, row, stopped):
    try:
        path = engine_socket()
        if not path:
            return
        # Sample once near startup, then twice a second. Avoid contending
        # continuously with a CPU-bound program near the hard limit.
        delay = 0.12
        while not stopped.wait(delay):
            delay = 0.5
            data = stats(path, container)
            cpu = data.get("cpu_stats", {}).get("cpu_usage", {})
            memory = data.get("memory_stats", {})
            maximum(row, "cpu_ns_observed", cpu.get("total_usage"))
            maximum(row, "memory_peak_bytes", memory.get("max_usage"))
            maximum(row, "memory_sample_max_bytes", memory.get("usage"))
    except ERRORS:
        # Counters are optional. A missing sample is never reported as zero.
        return


def inspect_exit(container, row):
    info = json.loads(docker("inspect", "--type", "container", container))[0]
    state = info["State"]
    # A failed or delayed kill can leave Docker reporting a provisional 0.
    stopped = not state.get("Running") and state.get("Status", "exited") == "exited"
    if stopped:
        row.update(exit=state["ExitCode"], oom_killed=state["OOMKilled"])
    if stopped and row["termination"] != "wall-timeout":
        if row["oom_killed"]:
            row["termination"] = "docker-oom"
        elif row["exit"] == 0:
            row["termination"] = "completed"
        else:
            # Exit status alone proves neither a signal nor its source.
            row["termination"] = "nonzero-unknown"
    # The image index can identify the host architecture instead of the
    # selected manifest when Docker is emulating a different platform.
    manifest = info.get("ImageManifestDescriptor") or {}
    target = manifest.get("platform") or {}
    if target.get("os") and target.get("architecture"):
        row["platform"] = target["os"] + "/" + target["architecture"]
    row["manifest"] = manifest.get("digest")


class Observation:
    def __init__(self):
        self.data = {
            "platform": None,
            "manifest": None,
            "exit": None,
            "oom_killed": None,
            "termination": "unknown",
            "cpu_ns_observed": None,
            "memory_peak_bytes": None,
            "memory_sample_max_bytes": None,
            "wall_ms": None,
        }

    @contextmanager
    def track(self, container):
        if not re.fullmatch(r"model-review-[a-f0-9]{32}", container):
            raise ValueError("Expected an isolated review container")
        stop = threading.Event()
        reader = threading.Thread(target=sample, args=(container, self.data, stop), daemon=True)
        reader.start()
        start = time.monotonic_ns()
        try:
            yield
        except ResourceLimit as exc:
            if exc.status == "timeout":
                self.data["termination"] = "wall-timeout"
            else:
                self.data["exit"] = exc.status
            raise
        finally:
            self.data["wall_ms"] = (time.monotonic_ns() - start) // 1_000_000
            stop.set()
            try:
                if self.data["termination"] == "wall-timeout":
                    # Stop first. Keep the stopped container until its platform
                    # and OOM state have been inspected, even on wall timeout.
                    try:
                        docker("kill", container)
                    except ERRORS:
                        pass
                reader.join(timeout=2)
                try:
                    inspect_exit(container, self.data)
                except ERRORS:
                    pass
            finally:
                try:
                    docker("rm", "-f", container)
                finally:
                    print("Blind execution metrics", json.dumps(self.data), flush=True)
