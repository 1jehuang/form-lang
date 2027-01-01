"""Offline analysis of a complete RTX recording. No Modal or CUDA dependency."""

import argparse
import json
from collections import defaultdict
from pathlib import Path
from statistics import median

from window import METHODS, MODES, ROUNDS, WINDOWS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def audit(header, rows):
    device = header["driver"]
    require(
        "RTX PRO 6000" in device["name"].upper() and device["sm"] == 120, "wrong target"
    )
    require(header["quote"]["gpu"] == "RTX-PRO-6000", "wrong plan")
    require(set(header["verified"]) == {w.name for w in WINDOWS}, "missing check")
    plan = [(w.name, *record) for w in WINDOWS for record in w.order()]
    samples = defaultdict(list)
    for row, key in zip(rows, plan, strict=True):
        require(
            tuple(row[k] for k in ("name", "trial", "mode", "method")) == key,
            "out of order",
        )
        # The hosted CPU clocks are quantized, not continuous per-event timers.
        for clock in ("wall_ns", "device_ns", "thread_ns", "process_ns"):
            require(type(row[clock]) is int and row[clock] >= 0, "invalid clock")
        require(0 < row["device_ns"] <= row["wall_ns"], "invalid event")
        if row["trial"]:
            samples[row["name"], row["mode"], row["method"]].append(row)
    require(
        sum(r["wall_ns"] for r in rows) < header["worker_ns"] < header["client_ns"],
        "inconsistent wall clocks",
    )
    for w in WINDOWS:
        counts = header["verified"][w.name]["outcomes"]
        require(sum(counts.values()) == w.slots * w.turns, "missing slot")
        if w.stress:
            require(
                0 < counts["0"] < w.slots and counts["13"] == 2 and counts["7"] > 0,
                "bad stress counts",
            )
        else:
            require(counts == {"0": w.slots}, "benchmark failure")
    return samples


def stats(w, rows):
    require(len(rows) == ROUNDS, "missing trial")
    elapsed = sum(r["wall_ns"] for r in rows)
    return (
        w.slots * ROUNDS * 1e9 / elapsed,
        median(r["wall_ns"] for r in rows) / 1e6,
        sum(r["device_ns"] for r in rows) / ROUNDS / 1e6,
    )


def report(path):
    header, *rows = [json.loads(line) for line in path.read_text().splitlines()]
    samples = audit(header, rows)
    print(
        header["driver"],
        len(rows),
        "graphs",
        sum(map(len, samples.values())),
        "measured",
    )
    print("shape   path     method  objects/s median-ms avgGPU-ms")
    for w in WINDOWS:
        if w.stress:
            continue
        for mode in MODES:
            for method in METHODS:
                value = stats(w, samples[w.name, mode, method])
                print(f"{w.name:7} {mode:8} {method:6} %10.0f %9.4f %9.4f" % value)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path)
    report(ap.parse_args().path)
