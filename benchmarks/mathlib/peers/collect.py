"""Print one TSV row per completed peer benchmark trial."""
import csv
from pathlib import Path
import sys


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def main(root):
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["trial", "verdict", "last_phase", "prep_s", "check_s", "total_s",
                  "cpu_s", "peak_rss_KiB", "cgroup_peak_bytes", "swap_peak_bytes", "oom_kills"])
    for trial in sorted(root.iterdir()):
        if not trial.is_dir():
            continue
        group, = rows(trial / "group.tsv")
        phases = rows(trial / "phases.tsv")
        prep = sum(float(p["wall_s"]) for p in phases if p["stage"] != "check")
        check = sum(float(p["wall_s"]) for p in phases if p["stage"] == "check")
        cpu = sum(float(p["user_s"]) + float(p["system_s"]) for p in phases)
        verdict = "accepted" if group["exit"] == "0" else "failed"
        if int(group["oom_kills"]):
            verdict = "memory limit"
        out.writerow([trial.name, verdict, phases[-1]["stage"], f"{prep:.2f}", f"{check:.2f}",
                      f"{prep + check:.2f}", f"{cpu:.2f}", max(int(p["peak_rss_KiB"]) for p in phases),
                      group["memory_peak_bytes"], group["swap_peak_bytes"], group["oom_kills"]])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
