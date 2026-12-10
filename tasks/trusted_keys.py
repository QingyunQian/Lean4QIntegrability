"""Print the public keys that the checks trust, as shell commands (Python 3.11+).

The keys are kept in `tasks/trusted_keys.toml`. A check reads each one from an
environment variable, so load them into a shell before replaying a receipt:

    eval "$(python3 tasks/trusted_keys.py)"

With `--base`, the keys are read from that commit instead of the working tree. A
pull request is checked against the keys of the branch it targets, so a change that
it makes to the file does not let it sign for itself. CI passes the event that
started the run with `--event`. For a pull request it runs on GitHub's test merge,
whose first parent `HEAD^1` is the commit of the target branch, and the keys are
read from there. Every other run reads the commit that it checks.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

import tomllib

ROOT = Path(__file__).resolve().parent.parent
FILE = "tasks/trusted_keys.toml"
# Checks whose signatures are given with the key of another check.
SHARED = {
    "LEAN_HUMAN_PUBLIC_KEY": "CRITERION_HUMAN_PUBLIC_KEY",
    "KNOWLEDGE_HUMAN_PUBLIC_KEY": "CRITERION_HUMAN_PUBLIC_KEY",
    "RELATION_HUMAN_PUBLIC_KEY": "CRITERION_HUMAN_PUBLIC_KEY",
}
NAME = re.compile(r"[A-Z][A-Z0-9_]*_PUBLIC_KEY")
# The key type and the key. The output is evaluated by a shell, so nothing else passes.
KEY = re.compile(r"ssh-ed25519 [A-Za-z0-9+/]+={0,2}")


def parse(text):
    """Every name a check reads, with its key."""
    keys = tomllib.loads(text)
    for name, key in keys.items():
        if not NAME.fullmatch(name):
            raise ValueError(f"{FILE}: {name!r} is not the name of a public key")
        if not isinstance(key, str) or not KEY.fullmatch(key):
            raise ValueError(f"{FILE}: {name} is not an Ed25519 public key")
    for name, source in SHARED.items():
        if name in keys:
            raise ValueError(f"{FILE}: {name} is read from {source}, remove it")
        if source not in keys:
            raise ValueError(f"{FILE}: {source} is missing")
        keys[name] = keys[source]
    return keys


def load(root=ROOT, base=None):
    """The trusted keys of the working tree, or of the commit `base`."""
    if base is None:
        return parse((root / FILE).read_text())
    shown = subprocess.run(
        ["git", "show", f"{base}:{FILE}"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if shown.returncode:
        raise ValueError(f"{FILE} cannot be read from {base}: {shown.stderr.strip()}")
    return parse(shown.stdout)


def target(event):
    """The commit whose keys a CI run started by `event` trusts, None for its own."""
    return "HEAD^1" if event == "pull_request" else None


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--base", help="Read the keys from this commit instead of the working tree"
    )
    source.add_argument(
        "--event",
        help="The GitHub event of a CI run; pull_request reads the keys from HEAD^1",
    )
    args = parser.parse_args()
    try:
        keys = load(base=args.base or target(args.event))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    for name, key in sorted(keys.items()):
        print(f"export {name}='{key}'")


if __name__ == "__main__":
    main()
