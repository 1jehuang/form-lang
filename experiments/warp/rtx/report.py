"""Offline analysis of a complete RTX recording. No Modal or CUDA dependency."""

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

from chain import ORDER, REPLAYS, STEPS, TURN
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


def chains(header, rows):
    require(
        header["driver"]["sm"] == 120 and "RTX PRO 6000" in header["driver"]["name"],
        "wrong device",
    )
    evidence = header["verified"]["chain"]
    require(len(evidence["history"]) == STEPS, "wrong turn count")
    totals = Counter()
    for page in evidence["history"]:
        require(sum(page.values()) == TURN.slots, "incomplete turn")
        totals.update(page)
    require(dict(totals) == evidence["outcomes"], "bad outcome totals")
    require(
        sum(row["wall_ns"] for row in rows) < header["worker_ns"] < header["client_ns"],
        "bad time bounds",
    )
    samples = defaultdict(Counter)
    for i, (method, row) in enumerate(
        zip(("joined", "separate", *ORDER), rows, strict=True)
    ):
        require(
            row["method"] == method
            and row["launches"] == (1 if method == "joined" else STEPS),
            "unexpected arm",
        )
        require(row["chains"] == (8 if i < 2 else REPLAYS), "unexpected repeats")
        require(
            row["wall_ns"] > 0 and row["thread_ns"] >= 0 and row["process_ns"] >= 0,
            "bad CPU or wall measurement",
        )
        if i >= 2:
            arm = samples[method]
            for field in ("wall_ns", "process_ns", "thread_ns", "chains"):
                arm[field] += row[field]
            arm["launches"] += row["launches"] * row["chains"]
    return samples


def chain_report(header, rows):
    samples = chains(header, rows)
    success = header["verified"]["chain"]["outcomes"]["0"]
    for method, sample in samples.items():
        wall = sample["wall_ns"] / 1e9
        thread, process = sample["thread_ns"] / 1e9, sample["process_ns"] / 1e9
        count = sample["chains"]
        print(
            f"{method}: {count} chains, {sample['launches']} launches, {success * count / wall:,.0f} objects/s, {wall:.6f} wall s, "
            f"{thread:.3f} launcher s ({thread / wall:.2%} of a core), {process:.3f} process s ({process / wall:.2%})"
        )


def report(path):
    header, *rows = [json.loads(line) for line in path.read_text().splitlines()]
    if "chain" in header["verified"]:
        return chain_report(header, rows)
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
