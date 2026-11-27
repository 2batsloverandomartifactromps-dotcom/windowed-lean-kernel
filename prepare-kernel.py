#!/usr/bin/env python3
"""Apply the verified source patch to the exact dependency in Lake's manifest."""
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LAKE = ROOT / ".lake"
DEP = LAKE / "packages/con-leche"
PATCH = ROOT / "patches/con-leche.patch"
# Exact contents installed by the previous release on this dependency revision.
PREVIOUS_BLOBS = {
    "ConLeche/Cached/ExprOpsC.lean": {
        "c8e59c70bc06d7dfe6bdbddddeededed3f4ed1ff", "8e0ae8035a62a38ee0875308630f6b38f908c376",
    },
    "ConLeche/Cached/StateC.lean": {"bbed77a36e27201a79fcb5c643aa0f9aec954e9d"},
}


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
            if actual == new:
                continue
            if actual != old and actual not in PREVIOUS_BLOBS.get(name, ()):
                raise SystemExit(f"local edits to {DEP / name} need review before applying the patch")
            pending.append((name, actual, new))
        if pending:
            # Build from the pin in a private index. Validate every replacement before
            # touching the checkout. Interrupted installs resume file by file.
            with tempfile.TemporaryDirectory(dir=LAKE) as tmp:
                stage = Path(tmp)
                env = dict(os.environ, GIT_INDEX_FILE=str(stage / "index"))
                git("read-tree", pin, env=env)
                git("apply", "--cached", PATCH, env=env)
                for name, actual, new in pending:
                    if git("rev-parse", f":{name}", env=env, capture_output=True).stdout.strip() != new:
                        raise SystemExit(f"kernel patch produced unexpected contents for {name}")
                    dest = stage / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    with dest.open("wb") as out:
                        git("cat-file", "blob", new, stdout=out)
                    shutil.copymode(DEP / name, dest)
                    if git("hash-object", "--", name, capture_output=True).stdout.strip() != actual:
                        raise SystemExit(f"{DEP / name} changed while preparing the kernel")
                for name, _, _ in pending:
                    (stage / name).replace(DEP / name)


if __name__ == "__main__":
    main()
