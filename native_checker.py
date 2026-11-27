#!/usr/bin/env python3
"""Select the current native checker or train a profile-guided build from Lake's output."""
import concurrent.futures
import fcntl
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

import native_runtime

ROOT = Path(__file__).resolve().parent
BIN = ROOT / ".lake/build/bin"
BASE = BIN / "window-check"
TUNED = BIN / "window-check-pgo"
STAMP = BIN / "window-check-pgo.source"
RUNTIME_MARKER = "runtime " + native_runtime.RUNTIME_SHA + "\n"


def build_stamp(base=BASE):
    info = base.stat()
    return f"{info.st_dev} {info.st_ino} {info.st_size} {info.st_ctime_ns}\n"


def selected_checker(binaries=BIN):
    base = binaries / BASE.name
    tuned = binaries / TUNED.name
    try:
        stamp = (binaries / STAMP.name).read_text()
        source = build_stamp(base)
        if stamp in (source, source + RUNTIME_MARKER) and tuned.is_file():
            return tuned
    except FileNotFoundError:
        pass
    return base


def hot_source(obj):
    if not obj.endswith(".c.o.export"):
        return None
    src = Path(obj.removesuffix(".o.export"))
    if src.parent.name == "ir" and src.stem in {"WindowCheck", "WindowKernel", "WindowScan", "LiveRoots"}:
        return src
    if src.parent.parent.name == "ConLeche":
        if src.parent.name == "Cached" or (src.parent.name == "Kernel" and
                src.stem in {"Expr", "ExprOps", "FEnv", "Name", "LevelOps"}):
            return src
    return None


def native_link(work, tool, profile_cc, runtime, counts, training, tune_runtime=False):
    directory = work / ("instrumented" if training else "optimized")
    directory.mkdir()
    args = shlex.split((BIN / "window-check.rsp").read_text())
    jobs = []
    for i, arg in enumerate(args):
        src = hot_source(arg)
        if src is not None:
            obj = directory / f"{i}.o"
            jobs.append((src, obj))
            args[i] = str(obj)
    if not jobs:
        raise RuntimeError("Lake link response has no checker C objects")

    flags = ["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"]
    env = dict(os.environ)
    if training:
        env["LEAN_CC"] = profile_cc
        profile_flags = ["-fprofile-instr-generate", "-fprofile-update=atomic"]
        flags += ["-isystem", str(tool / "include/clang"), *profile_flags]
        args += ["-Wl,-u,__llvm_profile_runtime", str(runtime)]
    else:
        env.pop("LEAN_CC", None)
        profile_flags = ["-fprofile-instr-use=" + str(counts), "-flto=thin",
                         "-Werror=profile-instr-out-of-date", "-Wno-profile-instr-unprofiled"]
        flags += profile_flags
        args += ["-flto=thin", "-Wl,--thinlto-jobs=4", "-O3"]

    def compile_object(job):
        src, obj = job
        subprocess.run([tool / "bin/leanc", "-c", src, "-o", obj, *flags], check=True, env=env)

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(compile_object, jobs))
    if tune_runtime:
        args[:0] = native_runtime.compile_objects(tool, directory, profile_flags)
    response = directory / "link.rsp"
    response.write_text(shlex.join(args))
    binary = directory / "window-check"
    subprocess.run([tool / "bin/clang", "-o", binary, "@" + str(response)], check=True)
    return binary


def train(work, tool, tune_runtime):
    stamp = build_stamp()
    if tune_runtime:
        native_runtime.validate(native_runtime.KIT)
        cc = str(tool / "bin/clang")
        profdata = native_runtime.KIT / "sdk/bin/llvm-profdata"
        runtime = native_runtime.KIT / native_runtime.PROFILE
    else:
        local_tools = str(ROOT / ".lake/profile-llvm/bin")
        cc = (os.environ.get("PROFILE_CLANG") or shutil.which("clang", path=local_tools) or
              shutil.which("clang") or str(tool / "bin/clang"))
        compiler_dir = str(Path(shutil.which(cc) or cc).resolve().parent)
        profdata = (os.environ.get("LLVM_PROFDATA") or shutil.which("llvm-profdata", path=compiler_dir) or
                    shutil.which("llvm-profdata"))
        library = "libclang_rt.profile-x86_64.a"
        runtime = Path(subprocess.check_output([cc, "--print-file-name=" + library], text=True).strip())
    if not profdata or not runtime.is_file():
        raise RuntimeError("set PROFILE_CLANG and LLVM_PROFDATA to a host LLVM installation with compiler-rt profiling")
    counts = work / "counts.profdata"
    instrumented = native_link(work, tool, cc, runtime, counts, training=True, tune_runtime=tune_runtime)
    proof, header, plan = (work / name for name in ("train.ndjson", "header.ndjson", "plan"))
    with proof.open("wb") as out:
        subprocess.run(["lake", "env", "leanexport", "Init.Data.List.Lemmas"], cwd=ROOT, stdout=out, check=True)
    with proof.open("rb") as f:
        header.write_bytes(f.readline())
    with proof.open("rb") as f:
        subprocess.run([ROOT / "retention", plan], stdin=f, check=True)
    raw = work / "train.profraw"
    env = dict(os.environ, LEAN_NUM_THREADS="4", LEAN_STACK_SIZE_KB="262144")
    argv = [header, proof, plan]

    def verify(binary, run_env):
        output = subprocess.check_output([binary, *argv], env=run_env, text=True)
        if not re.fullmatch(r"accepted [1-9][0-9]* solution declarations and 0 challenge declarations\s*", output):
            raise RuntimeError("training export did not receive the expected verdict")
        return output

    expected = verify(instrumented, dict(env, LLVM_PROFILE_FILE=str(raw)))
    merge_env = dict(os.environ, LD_LIBRARY_PATH=str(tool / "lib")) if tune_runtime else None
    subprocess.run([profdata, "merge", "-o", counts, raw], env=merge_env, check=True)
    optimized = native_link(work, tool, cc, runtime, counts, training=False, tune_runtime=tune_runtime)
    if verify(optimized, env) != expected or build_stamp() != stamp:
        raise RuntimeError("the build or training verdict changed during optimization")
    # Publish only the tested executable. A new Lake executable selects the portable build
    # until that exact build has been optimized. A running cache worker observes the change.
    (work / "source").write_text(stamp + (RUNTIME_MARKER if tune_runtime else ""))
    optimized.replace(TUNED)
    (work / "source").replace(STAMP)


def main():
    if sys.argv[1:] in (["--build-profile"], ["--build-runtime-profile"]):
        with (BIN / "window-check-pgo.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            tool = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
            if sys.argv[1] == "--build-runtime-profile":
                native_runtime.prepare(tool)
            tune_runtime = native_runtime.KIT.is_dir() and native_runtime.compatible(tool)
            wanted = build_stamp() + (RUNTIME_MARKER if tune_runtime else "")
            if selected_checker() != TUNED or STAMP.read_text() != wanted:
                with tempfile.TemporaryDirectory(dir=BIN) as tmp:
                    train(Path(tmp), tool, tune_runtime)
        print(selected_checker())
    elif sys.argv[1:] == ["--print-path"]:
        print(selected_checker())
    else:
        checker = selected_checker()
        os.execv(checker, [str(checker), *sys.argv[1:]])


if __name__ == "__main__":
    main()
