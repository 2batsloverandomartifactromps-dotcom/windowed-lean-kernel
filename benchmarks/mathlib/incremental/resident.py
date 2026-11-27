"""Run four requests in one resident window-check process on the pinned Arena export.

Example (Linux cgroup v2, systemd user services, Python 3.11):
  systemd-run --user --wait --pipe -p MemoryMax=2G -p MemorySwapMax=0 \
    -p OOMPolicy=continue -p LimitSTACK=1073741824 \
    taskset -c 0-3 python3 benchmarks/mathlib/incremental/resident.py \
    CHECKER MATHLIB.ndjson PLAN_DIR PRIME_CHALLENGE.ndjson NEW_OUTPUT_DIR

The seed starts an empty worker. Input preparation is untimed and filesystem
cache is uncontrolled. Worker snapshots use a private on-disk TMPDIR.
"""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time


MATHLIB_SIZE = 6_326_141_213
MATHLIB_SHA256 = "f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec"
PRIME_SHA256 = "7465ad7f44b86a83d628d9588c0f6455df5931bc14bc722dff105a1e529905f6"
SOLUTION_COUNT = 721_845
PRIME_COUNT = 382
FIRST_EXPR = 107_037_712
NAME_ID = 4_273_915
NEW_NAME = "windowBenchmarkIdentity"
PRIME_TARGET = "axiom Nat.exists_infinite_primes"
APPEND_TARGET = f"axiom {NEW_NAME}"


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def ndjson(rows):
    return b"".join((json.dumps(row, separators=(",", ":")) + "\n").encode() for row in rows)


def identity_rows(name_id, first_expr):
    def binder(kind, index, domain, body):
        return {"ie": index, kind: {"name": 0, "type": domain, "body": body,
                                     "binderInfo": "default"}}

    i = first_expr
    return [
        {"in": name_id, "str": {"pre": 0, "str": NEW_NAME}},
        {"ie": i, "sort": 0},
        {"ie": i + 1, "bvar": 0},
        {"ie": i + 2, "bvar": 1},
        binder("forallE", i + 3, i + 1, i + 2),
        binder("forallE", i + 4, i, i + 3),
        binder("lam", i + 5, i + 1, i + 1),
        binder("lam", i + 6, i, i + 5),
    ]


def prepare(solution, plan, prime, work):
    if solution.stat().st_size != MATHLIB_SIZE:
        raise RuntimeError("solution size differs from the pinned Arena export")
    prime_hash = digest(prime)
    if prime_hash != PRIME_SHA256:
        raise RuntimeError("challenge digest differs from the independent prime challenge")
    sizes = [int(n) for n in (plan / "sizes").read_text().splitlines()]
    if len(sizes) < 2 or min(sizes) < 1 or sum(sizes) != MATHLIB_SIZE:
        raise RuntimeError("plan must partition the pinned solution into at least two windows")

    appendix = ndjson(identity_rows(NAME_ID, FIRST_EXPR) + [
        {"thm": {"name": NAME_ID, "type": FIRST_EXPR + 4, "value": FIRST_EXPR + 6,
                 "levelParams": []}},
    ])
    appended = work / "appended.ndjson"
    source_hash, appended_hash = hashlib.sha256(), hashlib.sha256()
    total = 0
    last = b""
    with solution.open("rb") as source, appended.open("xb") as dest:
        while chunk := source.read(8 << 20):
            source_hash.update(chunk)
            appended_hash.update(chunk)
            dest.write(chunk)
            total += len(chunk)
            last = chunk[-1:]
        if total != MATHLIB_SIZE or source_hash.hexdigest() != MATHLIB_SHA256 or last != b"\n":
            raise RuntimeError("solution bytes differ from the pinned, newline-terminated export")
        dest.write(appendix)
        appended_hash.update(appendix)
        dest.flush()
        os.fsync(dest.fileno())

    appended_plan = work / "appended-plan"
    appended_plan.mkdir()
    # The new theorem references only the names and expressions it supplies.
    # All its rows belong to the old final window, so retirement stays identical.
    for w in range(len(sizes)):
        name = f"{w}.plan"
        shutil.copyfile(plan / name, appended_plan / name)
    new_sizes = sizes[:-1] + [sizes[-1] + len(appendix)]
    (appended_plan / "sizes").write_text("".join(f"{n}\n" for n in new_sizes))

    challenge = work / "identity-challenge.ndjson"
    challenge.write_bytes(ndjson(
        [{"meta": {"format": {"version": "3.1.0"}}}] + identity_rows(1, 0)[:6] +
        [{"axiom": {"name": 1, "type": 4, "levelParams": [], "isUnsafe": False}}]
    ))
    return appended, appended_plan, challenge, {
        "solution_sha256": source_hash.hexdigest(),
        "appended_sha256": appended_hash.hexdigest(),
        "prime_challenge_sha256": prime_hash,
        "identity_challenge_sha256": digest(challenge),
        "original_window_sizes": sizes,
        "appended_window_sizes": new_sizes,
    }


def cgroup_dir():
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            return Path("/sys/fs/cgroup") / line[3:].lstrip("/")
    raise RuntimeError("cgroup v2 is required")


def memory_events(cgroup):
    return {name: int(count) for name, count in
            (line.split() for line in (cgroup / "memory.events").read_text().splitlines())}


class Peaks:
    """A writable peak file resets the view associated with its open descriptor."""

    def __init__(self, path):
        try:
            self.fd = os.open(path, os.O_RDWR)
            self.writable = True
        except OSError:
            self.fd = os.open(path, os.O_RDONLY)
            self.writable = False

    def reset(self):
        if self.writable:
            try:
                os.lseek(self.fd, 0, os.SEEK_SET)
                os.write(self.fd, b"0\n")
            except OSError:
                self.writable = False

    def read(self):
        os.lseek(self.fd, 0, os.SEEK_SET)
        return int(os.read(self.fd, 128))

    def scope(self):
        return "request" if self.writable else "cgroup-lifetime"

    def close(self):
        os.close(self.fd)


def worker_stats(proc):
    fields = (proc / "stat").read_text().rsplit(")", 1)[1].split()
    user, system = int(fields[11]), int(fields[12])
    hwm = next(int(line.split()[1]) for line in (proc / "status").read_text().splitlines()
               if line.startswith("VmHWM:"))
    return user, system, hwm


def run(checker, solution, plan, prime, out, threads):
    filesystem = subprocess.check_output(["stat", "-f", "-c", "%T", out.parent], text=True).strip()
    if filesystem in {"tmpfs", "ramfs", "devtmpfs"}:
        raise RuntimeError("place output and the worker TMPDIR on a disk-backed filesystem")
    out.mkdir(mode=0o700)
    with TemporaryDirectory(dir=out) as scratch:
        measure(checker, solution, plan, prime, out, threads, Path(scratch), filesystem)


def measure(checker, solution, plan, prime, out, threads, work, filesystem):
    temp = work / "snapshots"
    temp.mkdir()
    appended, appended_plan, challenge, inputs = prepare(solution, plan, prime, work)
    windows = len(inputs["original_window_sizes"])
    cgroup = cgroup_dir()
    inputs.update({
        "checker_sha256": digest(checker),
        "cpu_affinity": sorted(os.sched_getaffinity(0)),
        "lean_threads": threads,
        "tmpdir": str(temp),
        "filesystem": filesystem,
        "cgroup": str(cgroup),
        "memory_max": (cgroup / "memory.max").read_text().strip(),
        "memory_swap_max": (cgroup / "memory.swap.max").read_text().strip(),
    })
    (out / "inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")

    ticks = os.sysconf("SC_CLK_TCK")
    specs = [
        ("cold_seed", solution, plan, prime, "auto", SOLUTION_COUNT, PRIME_COUNT, PRIME_TARGET, 0),
        ("exact_hit", solution, plan, prime, "auto", SOLUTION_COUNT, PRIME_COUNT, PRIME_TARGET,
         SOLUTION_COUNT),
        ("append", appended, appended_plan, challenge, "auto", SOLUTION_COUNT + 1, 1, APPEND_TARGET,
         None),
        ("full_refresh", appended, appended_plan, challenge, "full", SOLUTION_COUNT + 1, 1,
         APPEND_TARGET, 0),
    ]
    header = ["phase", "wall_s", "user_s", "sys_s", "cpu_s", "worker_peak_rss_KiB",
              "cgroup_peak_bytes", "cgroup_peak_scope", "swap_peak_bytes", "swap_peak_scope",
              "oom", "oom_kills", "count", "challenge_count", "reused", "anchor_windows", "challenge_reused"]
    initial_events = memory_events(cgroup)
    peak = Peaks(cgroup / "memory.peak")
    swap = Peaks(cgroup / "memory.swap.peak")
    log = out / "worker.log"
    try:
        with log.open("wb") as stderr, (out / "requests.tsv").open("w") as stats, \
                (out / "replies.jsonl").open("w") as replies:
            writer = csv.writer(stats, delimiter="\t", lineterminator="\n")
            writer.writerow(header)
            env = {**os.environ, "TMPDIR": str(temp), "LEAN_NUM_THREADS": str(threads)}
            with subprocess.Popen([checker, "--worker"], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=stderr, env=env, text=True) as p:
                proc = Path(f"/proc/{p.pid}")
                try:
                    for phase, src, src_plan, claim, mode, count, claims, target, reused in specs:
                        request = json.dumps({"solution": str(src), "plan": str(src_plan),
                                              "challenge": str(claim), "mode": mode}) + "\n"
                        log_start = log.stat().st_size
                        events = memory_events(cgroup)
                        peak.reset()
                        swap.reset()
                        (proc / "clear_refs").write_text("5\n")
                        user, system, _ = worker_stats(proc)
                        start = time.monotonic()
                        p.stdin.write(request)
                        p.stdin.flush()
                        reply_line = p.stdout.readline()
                        elapsed = time.monotonic() - start
                        if not reply_line:
                            raise RuntimeError(f"worker exited during {phase}; see {log}")
                        end_user, end_system, rss = worker_stats(proc)
                        reply = json.loads(reply_line)
                        replies.write(json.dumps({"phase": phase, "request": json.loads(request),
                                                 "reply": reply}) + "\n")
                        replies.flush()
                        end_events = memory_events(cgroup)
                        oom = end_events["oom"] - events["oom"]
                        kills = end_events["oom_kill"] - events["oom_kill"]
                        cpu = (end_user - user + end_system - system) / ticks
                        writer.writerow([
                            phase, f"{elapsed:.6f}", f"{(end_user - user) / ticks:.6f}",
                            f"{(end_system - system) / ticks:.6f}", f"{cpu:.6f}", rss,
                            peak.read(), peak.scope(), swap.read(), swap.scope(), oom, kills,
                            reply.get("count"), reply.get("challengeCount"), reply.get("reused"),
                            reply.get("anchorWindows"), reply.get("challengeReused"),
                        ])
                        stats.flush()
                        with log.open("rb") as diagnostics:
                            diagnostics.seek(log_start)
                            progress = diagnostics.read().splitlines()
                        if (not reply.get("ok") or reply["count"] != count or
                                reply["challengeCount"] != claims or reply["targets"] != [target] or
                                reply["anchorWindows"] != windows - 1):
                            raise RuntimeError(f"unexpected {phase} response: {reply}")
                        if reused is None:
                            if not 0 < reply["reused"] < SOLUTION_COUNT:
                                raise RuntimeError(f"append did not reuse a proper prefix: {reply}")
                        elif reply["reused"] != reused:
                            raise RuntimeError(f"unexpected {phase} reuse count: {reply}")
                        if reply.get("challengeReused") is not (phase == "exact_hit"):
                            raise RuntimeError(f"unexpected challenge-receipt reuse: {reply}")
                        if phase == "exact_hit" and any(line.startswith(b"window ") for line in progress):
                            raise RuntimeError("exact hit processed solution windows")
                        if kills:
                            raise RuntimeError(f"cgroup reported an OOM kill during {phase}")
                        print(f"{phase}: {elapsed:.3f} s, {cpu:.3f} CPU s, "
                              f"{rss} KiB RSS, {reply['reused']} reused", flush=True)
                    p.stdin.close()
                    if p.wait(timeout=60) != 0:
                        raise RuntimeError(f"worker failed to shut down; see {log}")
                finally:
                    if p.poll() is None:
                        p.kill()
    finally:
        final_events = memory_events(cgroup)
        (out / "cgroup.json").write_text(json.dumps({
            "memory_peak_bytes": int((cgroup / "memory.peak").read_text()),
            "memory_swap_peak_bytes": int((cgroup / "memory.swap.peak").read_text()),
            "events": {k: count - initial_events.get(k, 0) for k, count in final_events.items()},
        }, indent=2) + "\n")
        peak.close()
        swap.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for name in ("checker", "solution", "plan", "prime_challenge", "output"):
        parser.add_argument(name, type=lambda p: Path(p).resolve())
    parser.add_argument("--threads", type=int, default=4, help="Lean solution workers (default 4)")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    run(args.checker, args.solution, args.plan, args.prime_challenge, args.output, args.threads)


if __name__ == "__main__":
    main()
