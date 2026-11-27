"""Build two original Lean runtime objects alongside the checker for cross-module optimization."""
import hashlib
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
RUNTIME_SHA = "935ae4d9fb1186821124f9d36f1ccb66ef9c6bb035096394edcdd46d59575b04"
KIT_SHA = "9e2a3c43802cbd69e2ce7822127ec2c423ffffd542ff3f3f59d8f7b362bd7161"
KIT = Path(__file__).resolve().parent / ".lake/runtime-4.36.0-x86_64"
PROFILE = Path("sdk/lib/clang/23/lib/x86_64-unknown-linux-gnu/libclang_rt.profile.a")

# The SDK is the one used to build this Linux release. The development packages
# provide only headers. Linking uses the libc++, GMP and glibc from the Lean toolchain.
ARCHIVES = {
    "lean": (f"https://codeload.github.com/leanprover/lean4/tar.gz/{LEAN_REV}",
             "32117b9bee5e57fcab7bcc3cedfcf159037e829932a063855a734299b21430e6"),
    "mimalloc": ("https://codeload.github.com/microsoft/mimalloc/tar.gz/refs/tags/v3.4.5",
                 "19a43af0645c57d348e729d5b31e23e912582911bb1047f795790834d3416221"),
    "sdk": ("https://github.com/leanprover/lean-llvm/releases/download/23.1.1/lean-llvm-x86_64-linux-gnu.tar.zst",
            "7ae1b98ee3d7d44e23a53e1b03cfef1a46f33027c2711557ccc1aceefb6df847"),
    "libc": ("https://deb.debian.org/debian/pool/main/g/glibc/libc6-dev_2.36-9+deb12u14_amd64.deb",
             "0218fc2befcd784c1b0c6292c0a137ce89fad054efaa579ad083bee0f2c01aae"),
    "gmp": ("https://archive.ubuntu.com/ubuntu/pool/main/g/gmp/libgmp-dev_6.3.0+dfsg-5ubuntu2_amd64.deb",
            "b43e38f2d5ae4aa38471e1b3f90ed63e96c2ce614ffe496cdcd72f9944e87a4a"),
}


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def compatible(tool):
    archive = tool / "lib/lean/libleanrt.a"
    return (platform.system() == "Linux" and platform.machine() == "x86_64" and
            archive.is_file() and digest(archive) == RUNTIME_SHA)


def validate(directory):
    entries = hashlib.sha256()
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            raise RuntimeError(f"unexpected symlink in runtime build inputs: {path}")
        if path.is_file():
            entries.update(f"{digest(path)}  {path.relative_to(directory).as_posix()}\n".encode())
    if entries.hexdigest() != KIT_SHA:
        raise RuntimeError(f"runtime build inputs differ from the pinned sources in {directory}")


def prepare(tool):
    if not compatible(tool):
        raise RuntimeError("runtime optimization requires the official Lean 4.36.0 x86-64 Linux runtime")
    if KIT.is_dir():
        return
    with tempfile.TemporaryDirectory(dir=KIT.parent) as tmp:
        work = Path(tmp)
        stage = work / "kit"
        stage.mkdir()
        for name, (url, expected) in ARCHIVES.items():
            archive = work / name
            subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", archive, url], check=True)
            if digest(archive) != expected:
                raise RuntimeError(f"unexpected SHA-256 digest for {name}")
            if name in ("gmp", "libc"):
                unpack = work / (name + "-dev")
                subprocess.run(["dpkg-deb", "-x", archive, unpack], check=True)
                if name == "libc":
                    (unpack / "usr/include").rename(stage / name)
                else:
                    (stage / name).mkdir()
                    shutil.copyfile(unpack / "usr/include/x86_64-linux-gnu/gmp.h", stage / name / "gmp.h")
            else:
                dest = stage / name
                dest.mkdir()
                members = {
                    "lean": [f"lean4-{LEAN_REV}/src/runtime"],
                    "mimalloc": ["mimalloc-3.4.5/src", "mimalloc-3.4.5/include"],
                    "sdk": ["lean-llvm/include/c++/v1", "lean-llvm/include/x86_64-unknown-linux-gnu/c++/v1",
                            "lean-llvm/bin/llvm-profdata", "lean-llvm/" + str(PROFILE.relative_to("sdk"))],
                }[name]
                subprocess.run(["tar", "-xf", archive, "-C", dest, "--strip-components=1", *members], check=True)
            archive.unlink()
        if digest(stage / "mimalloc/include/mimalloc.h") != digest(tool / "include/lean/mimalloc.h"):
            raise RuntimeError("allocator headers differ from the Lean release")
        validate(stage)
        stage.rename(KIT)


def compile_objects(tool, directory, profile_flags):
    sdk = KIT / "sdk/include"
    flags = [tool / "bin/clang", "-x", "c++", "-std=c++20", "-fPIC", "-ftls-model=local-exec",
             "-ffp-contract=off", "-O3", "-DNDEBUG", "-DLEAN_MULTI_THREAD", "-DLEAN_USE_GMP", "-nostdinc++",
             "-isystem", sdk / "x86_64-unknown-linux-gnu/c++/v1", "-isystem", sdk / "c++/v1",
             "-isystem", tool / "include/clang", "-isystem", KIT / "libc/x86_64-linux-gnu",
             "-isystem", KIT / "libc", "-I", KIT / "gmp", "-I", tool / "include",
             "-I", KIT / "lean/src", "-Wno-deprecated", *profile_flags]
    # These flags match add_mimalloc_variant for libleanrt.a (local-exec).
    allocator = ["-DMI_MAX_ALIGN_SIZE=8", "-DMI_SECURE=0", "-DMI_WIN_NOREDIRECT",
                 "-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-I", KIT / "mimalloc/include",
                 "-I", KIT / "mimalloc/src"]
    objects = []
    for unit, extra in (("object", []), ("mimalloc", allocator)):
        obj = directory / (unit + ".o")
        subprocess.run([*flags, *extra, "-c", KIT / f"lean/src/runtime/{unit}.cpp", "-o", obj], check=True)
        objects.append(str(obj))
    return objects
