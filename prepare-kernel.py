#!/usr/bin/env python3
"""Apply the verified source patch to the exact dependency in Lake's manifest."""
import fcntl
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LAKE = ROOT / ".lake"
DEP = LAKE / "packages/con-leche"
PATCH = ROOT / "patches/con-leche.patch"


def git(*args, **kwargs):
    return subprocess.run(["git", "-C", DEP, *args], check=True, text=True, **kwargs)


def main():
    LAKE.mkdir(exist_ok=True)
    with (LAKE / "prepare-kernel.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        has_head = (DEP / ".git").exists() and subprocess.run(
            ["git", "-C", DEP, "rev-parse", "--verify", "--quiet", "HEAD"],
            stdout=subprocess.DEVNULL).returncode == 0
        if not has_head:
            subprocess.run(["lake", "env", "true"], cwd=ROOT, check=True)
        packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        pin, = [p["rev"] for p in packages if p["name"].strip("«»") == "con-leche"]
        if git("rev-parse", "HEAD", capture_output=True).stdout.strip() != pin:
            raise SystemExit("con-leche checkout differs from the pinned manifest revision")

        blobs = re.findall(r"^index ([0-9a-f]+)\.\.([0-9a-f]+) [0-7]+\n"
                           r"--- a/[^\n]+\n\+\+\+ b/([^\n]+)$", PATCH.read_text(), re.M)
        if not blobs:
            raise SystemExit("missing source blobs in kernel patch")
        pending = []
        for old, new, name in blobs:
            actual = git("hash-object", "--", name, capture_output=True).stdout.strip()
            if actual == old:
                pending.append(f"--include={name}")
            elif actual != new:
                raise SystemExit(f"local edits to {DEP / name} need review before applying the patch")
        if pending:
            git("apply", "--check", *pending, PATCH)
            git("apply", *pending, PATCH)


if __name__ == "__main__":
    main()
