"""JSON input and atomic receipt output for offline review tools."""

import json
import tempfile
from pathlib import Path


def read(path):
    return json.loads(path.read_text())


def save(path, data, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False) + "\n"
    if exclusive:
        with path.open("x") as stream:
            stream.write(text)
    else:
        with tempfile.NamedTemporaryFile(
            mode="w", dir=path.parent, delete=False
        ) as stream:
            stream.write(text)
        Path(stream.name).replace(path)
