"""Time an actual compiled Lean dependency graph through separate window-cache clients."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

PROJECT = Path(__file__).resolve().parents[3]


def source(directory, name, parents, count, edited=False):
    path = directory / "Bench" / f"{name}.lean"
    imports = [f"public import Bench.{p}" for p in parents]
    body = []
    for i in range(count):
        term = "p"
        for parent in parents:
            term = f"Bench.{parent}.t{i} P ({term})"
        if edited and i == 0:
            term = f"(fun q : P => q) ({term})"
        body.append(f"public theorem Bench.{name}.t{i} (P : Prop) (p : P) : P := {term}")
    path.write_text("\n".join(["module", "prelude", *imports, *body, ""]))
    subprocess.run(["lean", f"--root={directory}", "-o", path.with_suffix(".olean"), path],
                   env=dict(os.environ, LEAN_PATH=str(directory)), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir()
    branches, depth, declarations = 6, 4, 8
    with TemporaryDirectory(dir=args.output) as tmp, (args.output / "graph.tsv").open("w") as stats:
        work = Path(tmp).resolve()
        (work / "Bench").mkdir()
        graph = {"Base": []}
        leaves = []
        for branch in range(branches):
            parent = "Base"
            for level in range(depth):
                node = f"B{branch}D{level}"
                graph[node] = [parent]
                parent = node
            leaves.append(parent)
        graph["Root"] = leaves
        for node, parents in graph.items():
            source(work, node, parents, declarations)
        cli = [PROJECT / "window-cache", "--session-dir", work / "session"]
        writer = csv.writer(stats, delimiter="\t", lineterminator="\n")
        writer.writerow(["phase", "wall_s", "checked", "reused", "checked_modules"])
        try:
            for phase in ("seed", "repeat", "leaf_edit", "full_refresh"):
                if phase == "leaf_edit":
                    source(work, "B0D2", graph["B0D2"], declarations, edited=True)
                options = ["--full-refresh"] if phase == "full_refresh" else []
                start = time.monotonic()
                res = subprocess.run([*cli, "graph", *options, "--search-path", work, "Bench.Root"],
                                     check=True, capture_output=True, text=True)
                elapsed = time.monotonic() - start
                lines = res.stdout.splitlines()
                if not lines or lines[0] != "accepted Bench.Root":
                    raise RuntimeError(res.stdout)
                results = {}
                for row in lines[1:]:
                    key, n, _, *modules = row.split()
                    if len(set(modules)) != int(n):
                        raise RuntimeError(res.stdout)
                    results[key] = set(modules)
                all_nodes = {f"Bench.{name}" for name in graph}
                expected = (set() if phase == "repeat" else {"Bench.B0D2", "Bench.B0D3", "Bench.Root"}
                            if phase == "leaf_edit" else all_nodes)
                if results["checked"] != expected or results["reused"] != all_nodes - expected:
                    raise RuntimeError(f"{phase} disagrees with dependency graph: {res.stdout}")
                writer.writerow([phase, f"{elapsed:.5f}", len(expected), len(all_nodes - expected),
                                 ",".join(sorted(expected))])
                stats.flush()
        finally:
            subprocess.run([*cli, "stop"], check=True)


if __name__ == "__main__":
    main()
