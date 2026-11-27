"""Check mathlib under a 2 GiB cgroup limit, starting with a cold proof file."""
import ctypes
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def evict_and_count_cached_pages(path):
    with path.open("rb") as f:
        os.fsync(f.fileno())
        os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_COPY) as mapped:
            pages = (len(mapped) + mmap.PAGESIZE - 1) // mmap.PAGESIZE
            residency = (ctypes.c_ubyte * pages)()
            address = ctypes.addressof(ctypes.c_char.from_buffer(mapped))
            libc = ctypes.CDLL(None, use_errno=True)
            if libc.mincore(ctypes.c_void_p(address), ctypes.c_size_t(len(mapped)), residency):
                raise OSError(ctypes.get_errno(), "mincore failed")
            return sum(p & 1 for p in residency), pages


def main(solution, challenge, output):
    here = Path(__file__).resolve().parent
    output.mkdir()
    with TemporaryDirectory(dir=solution.parent) as tmp:
        work = Path(tmp)
        proof = work / "mathlib.ndjson"
        claim = work / "challenge.ndjson"
        # Private inodes allow eviction without changing anyone else's input cache.
        for source, destination in [(solution, proof), (challenge, claim)]:
            subprocess.run(["cp", "--reflink=auto", source, destination], check=True)
        with (output / "inputs.log").open("w") as log:
            for path in [proof, claim]:
                with path.open("rb") as f:
                    digest = hashlib.file_digest(f, "sha256").hexdigest()
                resident, total = evict_and_count_cached_pages(path)
                print(path.name, digest, f"{resident}/{total} resident pages", file=log)
                if resident:
                    raise RuntimeError(f"{path.name} still has cached pages")
        for name in ["runs.tsv", "memory.tsv"]:
            with (output.parent / name).open() as source:
                (output / name).write_text(source.readline())
        subprocess.run([
            "systemd-run", "--user", "--wait", "--pipe", "-p", "MemoryMax=2G",
            "-p", "MemorySwapMax=0", "-p", "LimitSTACK=1073741824",
            "/bin/bash", here / "trial.sh", here.parent.parent, output, work,
            proof, claim, "1", "1M", "1048576",
        ], check=True)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: cold-cap.py SOLUTION CHALLENGE NEW_SUBDIR_OF_WARM_RESULTS")
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
