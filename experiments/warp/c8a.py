"""Replay the Just Rust guest vs RTX capture. No cloud APIs or launches."""

import argparse
import json
from pathlib import Path

from economics import collect, price_groups

HERE = Path(__file__).resolve().parent
RTX = "RTX-PRO-6000"
QUOTE = 3.5326  # 2026-12-30 20:48 UTC, GPU + 2 cores + 6 GiB


def compare(reports, split=False):
    # First validate the real device/team labels and all the work counts.
    groups = collect(reports)
    teams = [r for r in reports if r["target"].startswith("C8a-")]
    (gpu,) = [r for r in reports if r["target"] == RTX]
    if not teams or any(r["plan"] != teams[0]["plan"] for r in teams):
        raise ValueError("expected a single whole-host price for all teams")
    if len({r["target"] for r in teams}) != len(teams):
        raise ValueError("duplicate team")
    # Keep separate time series. Team size is part of the method, never
    # averaged with another team or chosen after seeing a test sample.
    labels = set()
    for report in teams:
        if report["rounds"] != gpu["rounds"] or report["numpy"] != gpu["numpy"]:
            raise ValueError("incompatible benchmark settings")
        team = report["devices"]["cpu"]["threads"]
        if report["target"] != f"C8a-t{team}":
            raise ValueError("incorrect team label")
        labels.add(report["target"])
    choices = {}
    for (case, tier, target, mode), series in groups.items():
        if target in labels:
            choices[case, tier, "C8a", f"{target[4:]}:{mode}"] = series
        elif target == RTX:
            choices[case, tier, target, mode] = series
    by_target = {}
    for r in price_groups(choices, split):
        by_target[r["case"], r["contract"], r["target"]] = r
    for case, tier, target in sorted(by_target):
        if target != RTX:
            continue
        g = by_target[case, tier, RTX]
        c = by_target[case, "hot" if tier == "roundtrip" else tier, "C8a"]
        historical = c["usd_per_billion"] / g["usd_per_billion"]
        yield case, tier, c, g, historical, historical * gpu["plan"]["hourly_usd"] / QUOTE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--split-trials", action="store_true")
    args = parser.parse_args()
    reports = [
        json.loads(line)
        for prefix in ("modal", "c8a")
        for line in (HERE / f"{prefix}-2026-12-30.jsonl").read_text().splitlines()
    ]
    print("Millions/s and RTX/C8a ratios (>1 favors RTX). Roundtrip vs CPU hot.")
    print("case       contract       CPU team:mode                     CPU     RTX    speed   $ orig  $ quote")
    for case, tier, c, g, old, new in compare(reports, args.split_trials):
        a, b = c["per_second"] / 1e6, g["per_second"] / 1e6
        print(
            f"{case:10} {tier:14} {c['mode']:30} {a:7.3f} {b:7.3f} "
            f"{b/a:7.3f} {old:8.3f} {new:8.3f}"
        )


if __name__ == "__main__":
    main()
