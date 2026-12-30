# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2", "pyopencl>=2024.1"]
# ///
"""Form Warp: differential tests, then matched warm CPU and GPU measurements."""

import argparse
import datetime
import json
import os
import subprocess as sp
import sys
import tempfile
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

# Let CPU workers sleep while the integrated GPU uses the same power budget.
os.environ["OMP_WAIT_POLICY"] = "PASSIVE"
sys.dont_write_bytecode = True

import numpy as np
import pyopencl as cl
from arena import Arena, Engines
from build import ROOT, build
from cases import ORACLE, reference, same, sample, spans, validate


def regression(e):
    np.testing.assert_array_equal(e.table, ORACLE[:, :, 0] * 256 + ORACLE[:, :, 1])
    for row in ((14, 0, 1, 1), (0, 2, 1, 1), (0, 0, 257, 1), (0, 0, 1, 257)):
        try:
            validate(np.array([row], np.uint64), np.zeros((1, 256), np.uint8))
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed state {row}")
    # Equal sum and endpoints do not imply disjoint ownership.
    try:
        spans(np.array([0, 1, 3], np.uint32), np.array([2, 1, 1], np.uint64), 4)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted overlapping checkpoint")

    def exercise(data, first, last):
        validate(*data)
        middle = reference(data, first)
        uninterrupted = reference(data, first + last)
        for gpu in (False, True):
            a = Arena(e, len(data[0]), gpu)
            a.load(a.layout(data))
            a.dispatch(first)
            same(a.state(), middle)
            a.pack()
            a.checkpoint(middle)
            a.poison()
            a.restore()
            same(a.state(), middle)
            a.dispatch(last)
            same(a.state(), uninterrupted)

    # All masks must survive without even the first byte being rewritten.
    exercise(sample("masks", 65536), 0, 256)
    exercise(sample("mixed", 37), 13, 243)
    exercise((np.array([[13, 0, 0, 0]], np.uint64), np.zeros((1, 256), np.uint8)), 1, 1)
    # Every possible transition, including 0x00 and 0xff, in both engines.
    reg, page = sample("counter", 14 * 256)
    reg[:, 0], reg[:, 2:] = np.repeat(np.arange(14), 256), 1
    page[:, 0] = np.arange(14 * 256) % 256
    exercise((reg, page), 1, 1)
    # Every pair (remaining, fuel) in the admitted domain. One exhausted or
    # changed actor must not change any neighbor's buffer or continuation.
    reg, page = sample("counter", 257**2)
    reg[:, 1], reg[:, 2] = np.divmod(np.arange(len(reg)), 257)
    exercise((reg, page), 73, 183)
    print(
        "PASS: grant mutation, FIP table, all masks and grants, split resume, overlap rejection",
        file=sys.stderr,
        flush=True,
    )


def trials(names, rounds):
    # Rotate the order to avoid always giving one backend the same predecessor.
    for r in range(-2, rounds):
        start = r % len(names)
        for name in names[start:] + names[:start]:
            yield name, r >= 0


def record(samples, key, start, events):
    elapsed = perf_counter_ns() - start
    samples.setdefault(key, []).append(elapsed)
    if events:
        samples.setdefault(key + "_kernel", []).append(
            sum(ev.profile.end - ev.profile.start for ev in events)
        )


def report(row, samples):
    medians = {k: round(median(v) / 1000, 2) for k, v in samples.items()}
    print(
        row["case"], row["actors"], "median us:", medians, file=sys.stderr, flush=True
    )
    return {**row, "median_us": medians, "samples_ns": samples}


def dispatch(e, name, n, rounds):
    data = sample(name, n)
    expected = reference(data, 256)
    cpu, gpu = Arena(e, n, False), Arena(e, n, True)
    columns = gpu.layout(data)
    out = tuple(np.empty_like(a) for a in columns)
    samples = {}
    modes = ["cpu1", "cpu_team", "gpu", "gpu_copies"]
    if name == "counter" and n % 8 == 0:
        if np.any(data[0][:, 0] >= 10) or not np.all(data[0][:, 1:] == [0, 256, 256]):
            raise ValueError("not eligible for full counter specialization")
        modes.append("cpu_counter8")
    if n == 65536:
        modes.extend(["cpu_sliced", "gpu_sliced"])
    for key, measured in trials(modes, rounds):
        device = key.startswith("gpu")
        a = gpu if device else cpu
        if not device:
            e.team(1 if key == "cpu1" else e.threads)
        if key == "gpu_copies":
            start = perf_counter_ns()
            a.load(columns)
            event = a.dispatch(256)
            a.download(out)
        else:
            a.load(columns if device else data)
            start = perf_counter_ns()
            if key == "cpu_counter8":
                event = a.run("counter8", a.table)
            elif key.endswith("_sliced"):
                event = a.dispatch(32, turns=8)
            else:
                event = a.dispatch(256)
        if measured:
            record(samples, key, start, event)
        actual = tuple(x.T for x in out) if key == "gpu_copies" else a.state()
        same(actual, expected)
    return report(
        {
            "case": name,
            "actors": n,
            "commands": int(expected[0][:, 1].sum()),
            "input_sha256": sha256(data[0].tobytes() + data[1].tobytes()).hexdigest(),
        },
        samples,
    )


def cold(e, name, n, rounds):
    data = sample(name, n)
    middle, final = reference(data, 32), reference(data, 256)
    arenas = {"cpu": Arena(e, n, False), "gpu": Arena(e, n, True)}
    e.team(e.threads)
    for a in arenas.values():
        a.load(a.layout(data))
        a.dispatch(32)
        same(a.state(), middle)
    sizes, samples = set(), {}
    for key, measured in trials(list(arenas), rounds):
        a = arenas[key]
        start = perf_counter_ns()
        event = a.pack()
        if measured:
            record(samples, key + "_pack", start, event)
        sizes.add(a.checkpoint(middle))
        a.poison()
        start = perf_counter_ns()
        event = a.restore()
        if measured:
            record(samples, key + "_restore", start, event)
        same(a.state(), middle)
    for a in arenas.values():
        a.dispatch(224)
        same(a.state(), final)
    if len(sizes) != 1:
        raise ValueError("inconsistent compact sizes")
    return report(
        {
            "case": name,
            "actors": n,
            "packed_bytes": sizes.pop(),
            "wide_bytes": 288 * n,
            "narrow_bytes": 260 * n,
            "narrow_valid_bytes": 4 * n + int(middle[0][:, 3].sum()),
        },
        samples,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="run differential tests only"
    )
    parser.add_argument("--rounds", default=11, type=int)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("rounds must be positive")
    with tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        source, table, lib, inputs = build(Path(tmp))
        e = Engines(source, table, lib)
        cpu = next(
            s.split(":")[1].strip()
            for s in Path("/proc/cpuinfo").read_text().splitlines()
            if s.startswith("model name")
        )
        print(f"{cpu} x {e.threads} vs {e.device.name}", file=sys.stderr, flush=True)
        regression(e)
        if args.check:
            return
        result = {
            "time_utc": datetime.datetime.now(datetime.UTC).isoformat(),
            "cpu": cpu,
            "team": e.threads,
            "gpu": e.device.name,
            "driver": e.device.driver_version,
            "shared_memory": bool(e.device.host_unified_memory),
            "opencl": e.device.version,
            "gcc": sp.check_output(["gcc", "-dumpfullversion"], text=True).strip(),
            "numpy": np.__version__,
            "pyopencl": cl.VERSION_TEXT,
            "rounds": args.rounds,
            "form_version": sp.check_output(
                [ROOT / "form", "--version"], text=True
            ).strip(),
            "inputs": inputs,
            "load_start": os.getloadavg(),
            "dispatch": [
                dispatch(e, case, n, args.rounds)
                for n in [64, 4096, 65536]
                for case in ["counter", "mixed", "grouped", "source"]
            ],
            "checkpoints": [
                cold(e, case, 65536, args.rounds)
                for case in ["sparse", "mixed", "source"]
            ],
            "load_end": os.getloadavg(),
        }
        json.dump(result, sys.stdout, indent=2)
        print()


if __name__ == "__main__":
    main()
