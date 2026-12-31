"""Audit a complete rotated run, including warmups. No OpenCL or publisher required."""

import argparse
import json
from collections import defaultdict
from math import isclose, isfinite
from pathlib import Path
from statistics import median

import group

SAMPLES = Path(__file__).with_name("arc-2026-12-31.jsonl")
KEY = ("jobs", "parallel", "posts", "trial", "path")
COMMON = {*KEY, "wall_ms", "cpu_ms", "check_ms", "compiler_ms"}
NATIVE = {"os_ms", "gates_ms", "turns", "syscalls", "ticks"}
SESSION = {"open_ms", "post_ms", "close_ms", "collect_ms", "template_ms", "restore_ms"}


def expected():
    for jobs, lengths in group.SHAPES.items():
        for slots in (1, 4):
            for posts in lengths:
                for trial, mode in group.schedule(slots, posts):
                    yield jobs, slots, posts, trial, mode


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unique_fields(pairs):
    row = dict(pairs)
    check(len(pairs) == len(row), "duplicate JSON field")
    return row


def load(path):
    with path.open() as f:
        for line in f:
            yield json.loads(line, object_pairs_hook=unique_fields)


def validate(row, key):
    jobs, slots, posts, _, mode = key
    fields = COMMON | ({"kvm_ms"} if mode == "kvm" else NATIVE)
    if mode in ("stream", "reset"):
        fields |= SESSION
    check(isinstance(row, dict) and row.keys() == fields, f"wrong fields for {key}")
    check(
        tuple(row[k] for k in KEY) == key,
        f"missing or reordered window: expected {key}",
    )
    for name, value in row.items():
        if not name.endswith("_ms"):
            if name != "path":
                check(type(value) is int, f"invalid counter {name}")
            continue
        vector = name in ("compiler_ms", "os_ms")
        check(isinstance(value, list) == vector, f"invalid timing shape {name}")
        absent = mode == "stream" and name in ("template_ms", "restore_ms")
        for t in value if vector else [value]:
            check(
                type(t) in (int, float)
                and isfinite(t)
                and (t == 0 if absent else t > 0),
                f"invalid {name}",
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
            events = row["os_ms"]
            opening = events[0] if mode == "stream" else row["restore_ms"]
            posting = sum(events[int(mode == "stream") : -1]) + sum(row["compiler_ms"])
            check(
                opening <= row["open_ms"] + 1e-6
                and posting <= row["post_ms"] + 1e-6
                and events[-1] <= row["close_ms"] + 1e-6
                and posting + events[-1] + row["gates_ms"]
                <= row["post_ms"] + row["close_ms"] + 1e-6,
                "event outside phase",
            )
            used += row["restore_ms"] + row["collect_ms"] - row["check_ms"]
    check(used <= row["wall_ms"] + 1e-6, "event sum exceeds wall")


def audit(rows):
    groups = defaultdict(list)
    ticks = {}
    templates = {}
    for row, key in zip(rows, expected(), strict=True):
        try:
            validate(row, key)
        except (ValueError, OverflowError) as exc:
            raise ValueError(f"{key}: {exc}") from exc
        jobs, slots, posts, trial, mode = key
        if mode == "reset":
            check(
                templates.setdefault(key[:3], row["template_ms"]) == row["template_ms"],
                "changed template within group",
            )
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
    stream_wins = pairs = faster = configurations = 0
    best_drop_one = 0
    print(
        "jobs slots posts mode    wall_ms batches/s CPU_ms/batch OS_ms Warp_ms check_ms read+ms rate/KVM wins/KVM"
    )
    for (jobs, slots, posts, mode), samples in sorted(groups.items()):
        kvm = groups[jobs, slots, posts, "kvm"]
        wins = sum(
            a["wall_ms"] < b["wall_ms"] for a, b in zip(samples, kvm, strict=True)
        )
        count = slots * posts * len(samples)
        elapsed = sum(s["wall_ms"] for s in samples)
        rate = 1000 * count / elapsed
        control = sum(s["wall_ms"] for s in kvm)
        relative = control / elapsed
        if mode == "stream":
            stream_wins += wins
            pairs += len(samples)
            faster += relative > 1
            configurations += 1
            # Remove the same trial on both sides. Equal batch counts cancel.
            for a, b in zip(samples, kvm, strict=True):
                ratio = (control - b["wall_ms"]) / (elapsed - a["wall_ms"])
                best_drop_one = max(best_drop_one, ratio)
        cpu = sum(s["cpu_ms"] for s in samples) / count
        wall = median(s["wall_ms"] for s in samples)
        os_ms = median(
            s["kvm_ms"] if mode == "kvm" else sum(s["os_ms"]) for s in samples
        )
        warp = median(sum(s["compiler_ms"]) for s in samples)
        verify = median(s["check_ms"] for s in samples)
        read = "-"
        if mode in ("stream", "reset"):
            read = f"{median(s['collect_ms'] - s['check_ms'] for s in samples):.2f}"
        paired = "-" if mode == "kvm" else f"{wins}/{len(samples)}"
        print(
            f"{jobs:4} {slots:5} {posts:5} {mode:6} {wall:9.2f} {rate:9.2f} {cpu:12.2f} "
            f"{os_ms:6.2f} {warp:7.2f} {verify:8.2f} {read:>7} {relative:8.2%} {paired:>8}"
        )
        windows += len(samples)
        batches += count
        objects += count * jobs
        size += count * jobs * (2048 + 4 * (262144 if jobs == 1 else 1024))
    print(
        f"Stream faster: {stream_wins}/{pairs} pairs, {faster}/{configurations} rates. "
        f"Best stream/KVM rate after dropping one pair per case: {best_drop_one:.2%}"
    )
    print(
        f"Measured: {windows} windows, {batches} batches, {objects} objects, {size} ELF bytes"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path, nargs="?", default=SAMPLES)
    summarize(audit(load(parser.parse_args().samples)))
