"""Audit a complete rotated run, including warmups. No OpenCL or publisher required."""

import argparse
import json
from collections import defaultdict
from math import isclose, isfinite
from pathlib import Path
from statistics import median

import group

SAMPLES = Path(__file__).with_name("arc-2026-12-31.jsonl")


def expected():
    for jobs, lengths in group.SHAPES.items():
        for slots in (1, 4):
            for posts in lengths:
                for trial, mode in group.schedule(slots, posts):
                    yield jobs, slots, posts, trial, mode


def check(ok, message):
    if not ok:
        raise ValueError(message)


def validate(row, key):
    jobs, slots, posts, _, mode = key
    check(
        tuple(row[k] for k in ("jobs", "parallel", "posts", "trial", "path")) == key,
        f"missing or reordered window: expected {key}",
    )
    for name, value in row.items():
        if name.endswith("_ms"):
            times = value if isinstance(value, list) else [value]
            check(all(isfinite(t) and t >= 0 for t in times), f"invalid {name}")
    check(
        row["wall_ms"] > 0 and row["cpu_ms"] > 0 and row["check_ms"] > 0,
        "missing checked timing",
    )
    check(len(row["compiler_ms"]) == slots * posts, "missing Warp events")
    # Within-command durations only. Never subtract timestamps from different
    # kernels. All these phases are disjoint on the ordered worker queue.
    used = sum(row["compiler_ms"]) + row["check_ms"]
    if mode == "kvm":
        used += row["kvm_ms"]
    else:
        length = 1036 * jobs
        reads = posts * ((length + 65535) // 65536)
        writes = posts * ((length + 16383) // 16384)
        check(
            row["turns"] == 3 * (reads + 1)
            and row["syscalls"] == reads + writes + 2
            and 0 < row["ticks"] <= 2097152,
            "wrong scheduler counters",
        )
        count = 1 if mode == "direct" else posts + 1 + (mode == "stream")
        check(len(row["os_ms"]) == count, "missing scheduler events")
        used += sum(row["os_ms"]) + row["gates_ms"]
        if mode != "direct":
            phases = sum(row[k + "_ms"] for k in ("open", "post", "close", "collect"))
            check(
                isclose(phases, row["wall_ms"], abs_tol=1e-6)
                and row["collect_ms"] >= row["check_ms"],
                "inconsistent stream timing",
            )
            check(
                (row["template_ms"] > 0) == (mode == "reset")
                and (row["restore_ms"] > 0) == (mode == "reset"),
                "wrong reset control",
            )
            used += row["restore_ms"] + row["collect_ms"] - row["check_ms"]
    check(used <= row["wall_ms"] + 1e-6, "event sum exceeds wall")


def audit(rows):
    groups = defaultdict(list)
    ticks = {}
    for row, key in zip(rows, expected(), strict=True):
        validate(row, key)
        jobs, slots, posts, trial, mode = key
        if mode != "kvm":
            check(
                ticks.setdefault((jobs, posts), row["ticks"]) == row["ticks"],
                "changed native credit consumption",
            )
        if trial:
            groups[jobs, slots, posts, mode].append(row)
    return groups


def summarize(groups):
    windows = batches = objects = size = 0
    print(
        "jobs slots posts mode    wall_ms batches/s CPU_ms/batch OS_ms Warp_ms check_ms wins/KVM"
    )
    for (jobs, slots, posts, mode), samples in sorted(groups.items()):
        kvm = groups[jobs, slots, posts, "kvm"]
        wins = sum(
            a["wall_ms"] < b["wall_ms"] for a, b in zip(samples, kvm, strict=True)
        )
        count = slots * posts * len(samples)
        rate = 1000 * count / sum(s["wall_ms"] for s in samples)
        cpu = sum(s["cpu_ms"] for s in samples) / count
        wall = median(s["wall_ms"] for s in samples)
        os_ms = median(
            s["kvm_ms"] if mode == "kvm" else sum(s["os_ms"]) for s in samples
        )
        warp = median(sum(s["compiler_ms"]) for s in samples)
        verify = median(s["check_ms"] for s in samples)
        paired = "-" if mode == "kvm" else f"{wins}/{len(samples)}"
        print(
            f"{jobs:4} {slots:5} {posts:5} {mode:6} {wall:9.2f} {rate:9.2f} {cpu:12.2f} "
            f"{os_ms:6.2f} {warp:7.2f} {verify:8.2f} {paired:>6}"
        )
        windows += len(samples)
        batches += count
        objects += count * jobs
        size += count * jobs * (2048 + 4 * (262144 if jobs == 1 else 1024))
    print(
        f"Measured: {windows} windows, {batches} batches, {objects} objects, {size} ELF bytes"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path, nargs="?", default=SAMPLES)
    with parser.parse_args().samples.open() as f:
        summarize(audit(json.loads(line) for line in f))
