# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2", "pyopencl>=2024.1"]
# ///
"""Form Warp resident benchmark. No provisioning, even with --backend cuda."""

import argparse
import datetime
import json
import os
import sys
import tempfile
from hashlib import sha256
from pathlib import Path
from statistics import median
from time import perf_counter_ns

os.environ["OMP_WAIT_POLICY"] = "PASSIVE"
sys.dont_write_bytecode = True

import numpy as np

from cases import reference, sample
from devices import CPU, CUDA, HERE, OpenCL, compiler_source, cubin
from resident import (
    Buckets,
    Cold,
    Frames,
    Hot,
    Queue,
    Selection,
    bind,
    check_equal,
    layout,
    worker_count,
)
from stream import stream
from test_resident import regression

CASES = ("mixed", "grouped", "counter", "sparse", "source", "dense")


def fixture(name, n, source):
    if name != "dense":
        return sample(name, n, source)
    reg = np.full((n, 4), 256, np.uint64)
    reg[:, 0], reg[:, 1] = 10 + np.arange(n) % 4, 0
    page = np.random.default_rng(20261230).integers(0, 256, (n, 256), np.uint8)
    return reg, page


def trials(names, rounds):
    names = list(names)
    for trial in range(-2, rounds):
        i = trial % len(names)
        for name in names[i:] + names[:i]:
            yield name, trial >= 0


def work_counts(data, final):
    reg = data[0]
    delta = final[0][:, 1] - reg[:, 1]
    return {
        "commands": int(delta.sum()),
        "active": int(np.count_nonzero(delta)),
        "turns": int(((delta + 31) // 32).sum()),
        "completed": int(np.count_nonzero((delta > 0) & (final[0][:, 1] == reg[:, 3]))),
    }


class Trials:
    def __init__(self, e, n, rounds):
        self.e, self.n, self.rounds = e, n, rounds
        self.wall, self.device = {}, {}
        self.sizes = {"hot": 260 * n}

    def timed(self, name, commands, keep):
        wall, device = self.e.run(commands)
        if keep:
            self.wall.setdefault(name, []).append(wall)
            if device is not None:
                self.device.setdefault(name, []).append(device)

    def dispatch(self, data, mid, final, case):
        e, n = self.e, self.n
        dense = Hot(e, n)
        physical, expected = layout(e, data), layout(e, final)
        full = Selection(e, n)
        queue = Queue(dense, full)
        # One in-order submission with no host reads, waits, or full arena
        # copies between the initial run, suspend, in-place service and reply.
        cold = Cold(dense, case == "source")
        batches = {
            "hot_once": [dense.sweep()],
            "hot_eight": [dense.sweep(32)] * 8,
            "hot_tickets": [queue.call],
            "suspend_emit": [
                Queue(dense, full, rounds=1).call,
                cold.freeze,
                Queue(cold, full).call,
                cold.thaw(full, dense),
            ],
        }
        if case == "mixed":
            bins = Buckets(dense)
            batches["hot_online"] = [*bins.build, Queue(dense, bins).call]
        if e.cpu:
            batches["hot_simd"] = [dense.native()]
            if case == "counter":
                batches["hot_interleaved"] = [dense.counter8(data)]
        # An eager restore followed by a single fused completion is legal
        # if all that matters is a real suspension and a materialized reply.
        restored = Hot(e, n)
        first = dense.native(32) if e.cpu else dense.sweep(32)
        finish = restored.native() if e.cpu else restored.sweep()
        if "hot_interleaved" in batches:
            finish = restored.counter8(mid)
        batches["suspend_warp"] = [
            first,
            cold.freeze,
            cold.thaw(full, restored),
            finish,
        ]
        batches["suspend_fused"] = [
            first,
            cold.freeze,
            cold.thaw(full, restored, finish=True),
        ]
        if e.cpu:
            for codec in ("lz4", "zstd"):
                frames = Frames(dense, codec)
                batches["suspend_" + codec] = [
                    first,
                    frames.encode,
                    frames.thaw(full, restored),
                    finish,
                ]
        else:
            batches["hot_transfers"] = [queue.call]
            dst = tuple(np.empty_like(a) for a in expected)
        for name, keep in trials(batches, self.rounds):
            if name == "hot_transfers":
                start = perf_counter_ns()
                dense.put(physical)
                e.run(batches[name])
                e.read(dense.tags, dst[0])
                e.read(dense.pages, dst[1])
                if keep:
                    self.wall.setdefault(name, []).append(perf_counter_ns() - start)
                for a, b in zip(dst, expected, strict=True):
                    check_equal(a, b)
            else:
                dense.put(physical)
                self.timed(name, batches[name], keep)
                result = (
                    restored
                    if name.startswith("suspend_") and name != "suspend_emit"
                    else dense
                )
                result.verify(expected)
                if name == "hot_online":
                    bins.verify(data[0])

    def pack(self, mid, source, public):
        e, n = self.e, self.n
        hot = Hot(e, n)
        physical = layout(e, mid)
        hot.put(physical)
        arenas = {"warp": Cold(hot, public)}
        if e.cpu:
            arenas.update({name: Frames(hot, name) for name in ("lz4", "zstd")})
        # Measure only packing into provisioned capacity. Also time admission
        # into a new exact-size allocation including the high-water mark read.
        check_out = Hot(e, n)
        full = Selection(e, n)
        for name, keep in trials(arenas, self.rounds):
            a = arenas[name]
            fn = a.freeze if name == "warp" else a.encode
            self.timed(name + "_pack", [fn], keep)
            e.run([a.thaw(full, check_out)])
            check_out.verify(physical)
        for name, a in arenas.items():
            start = perf_counter_ns()
            e.run([a.freeze if name == "warp" else a.encode])
            a.compact()
            self.wall[name + "_admit_once"] = [perf_counter_ns() - start]
            if name == "warp":
                a.verify(mid, source)
                self.kinds = a.kinds
            self.sizes[name] = a.size
            e.run([a.thaw(full, check_out)])
            check_out.verify(physical)
        return arenas

    def resume(self, arenas, mid, final, case):
        e, n = self.e, self.n
        full = Selection(e, n)
        a = arenas["warp"]
        # A pristine device-local copy for repeatability, never read by the
        # scheduler. Identical setup for every full or partial cold trial.
        saved_tags, saved_pages = e.alloc(4 * n), e.alloc(a.words * 4)
        e.copy(saved_tags, a.tags, 4 * n)
        e.copy(saved_pages, a.pages, a.words * 4)

        def reset():
            e.copy(a.tags, saved_tags, 4 * n)
            e.copy(a.pages, saved_pages, a.words * 4)

        out = Hot(e, n)
        expected_mid, expected_final = layout(e, mid), layout(e, final)
        resume = Queue(a, full)
        unpack = a.thaw(full, out)
        modes = {
            "cold_tickets": [resume.call],
            "cold_once": [a.sweep(full)],
            "cold_tickets_emit": [resume.call, unpack],
            "fused_restore_run": [a.thaw(full, out, finish=True)],
        }
        for name, c in arenas.items():
            modes[name + "_restore"] = [c.thaw(full, out)]
            modes[name + "_restore_run"] = [
                c.thaw(full, out),
                out.native() if e.cpu else out.sweep(),
            ]
            if e.cpu and case == "counter":
                modes[name + "_restore_interleaved"] = [
                    c.thaw(full, out),
                    out.counter8(mid),
                ]
        for name, keep in trials(modes, self.rounds):
            reset()
            self.timed(name, modes[name], keep)
            if name in ("cold_once", "cold_tickets"):
                e.run([unpack])  # only for checking, not output-visible time
            out.verify(expected_mid if name.endswith("_restore") else expected_final)
        reset()
        # Randomly selected sorted wakes. Change the single page on each
        # trial and never give a CPU codec a repeated first page advantage.
        rng = np.random.default_rng(738)
        ids = np.sort(rng.choice(n, max(1, n // 100), replace=False))
        some = Selection(e, n, ids)
        small = Hot(e, some.m)
        subset, done = some.subset(mid), some.subset(final)
        expected_some, expected_done = layout(e, subset), layout(e, done)
        self.selected = work_counts(subset, done)
        self.selected["ids_sha256"] = sha256(ids.astype("<u4")).hexdigest()
        modes = {"fused_wake_pct_run": [a.thaw(some, small, finish=True)]}
        for name, c in arenas.items():
            modes[name + "_wake_pct"] = [c.thaw(some, small)]
            modes[name + "_wake_pct_run"] = [
                c.thaw(some, small),
                small.native() if e.cpu else small.sweep(),
            ]
            if e.cpu and case == "counter":
                modes[name + "_eight_wake_pct_run"] = [
                    c.thaw(some, small),
                    small.counter8(subset),
                ]
        # Don't bias small batches by requiring the full OpenMP team. Each
        # size is warmed and timed separately, not chosen per trial. Keep
        # the normal team unprefixed for compatibility with earlier records.
        teams = [None]
        if e.cpu:
            teams = [e.threads, *(k for k in (8, 4, 2, 1) if k < e.threads)]
        try:
            for team in teams:
                prefix = ""
                if e.cpu:
                    e.team(team)
                    if team != e.threads:
                        prefix = f"t{team}_"
                modes["cold_pct_emit"] = [Queue(a, some).call, a.thaw(some, small)]
                for name, keep in trials(modes, self.rounds):
                    self.timed(prefix + name, modes[name], keep)
                    small.verify(
                        expected_some if name.endswith("_pct") else expected_done
                    )
                    if name == "cold_pct_emit":
                        reset()
            # CPU sweep ends with one thread, also used for single wakes.
            one = Hot(e, 1)
            for r in range(-2, max(31, self.rounds)):
                sel = Selection(e, n, rng.integers(n, size=1))
                wanted = layout(e, sel.subset(mid))
                for name, c in arenas.items():
                    self.timed(name + "_wake_one", [c.thaw(sel, one)], r >= 0)
                    one.verify(wanted)
        finally:
            if e.cpu:
                e.team(e.threads)

    def record(self):
        return {
            "engine": self.e.name,
            "workers": worker_count(self.e, self.n),
            "sizes": self.sizes,
            "kinds": self.kinds,
            "selected": self.selected,
            "median_us": {k: round(median(v) / 1000, 3) for k, v in self.wall.items()},
            "wall_ns": self.wall,
            "device_ns": self.device,
        }


def clocks():
    return {
        "utc": datetime.datetime.now(datetime.UTC).isoformat(),
        "load": os.getloadavg(),
    }


def measure(packet, engines, rounds, n, names=CASES):
    if not 128 <= n <= 2**20 or not 0 <= rounds <= 101:
        raise ValueError("outside pilot limits")
    body, _, image, identity = packet
    src = compiler_source(body)
    report = {
        "start": clocks(),
        "rounds": rounds,
        "actors": n,
        "numpy": np.__version__,
        "identity": {
            **identity,
            "kernel_sha256": sha256(src.encode()).hexdigest(),
            "codecs_sha256": sha256((HERE / "conventional.c").read_bytes()).hexdigest(),
        },
        "devices": {},
        "results": [],
    }
    for e in engines:
        bind(e, packet)
        regression(e, image)
        list(stream([e], 192, 3, 0))
        print(
            "PASS",
            e.name,
            e.info["processor"],
            "all masks, grants, queue logs and compressed resume",
            file=sys.stderr,
            flush=True,
        )
        report["devices"][e.name] = e.info
    if rounds:
        for idx, name in enumerate(names):
            data = fixture(name, n, image)
            mid, final = reference(data, 32), reference(data, 256)
            metadata = {
                "case": name,
                "actors": n,
                "hot": work_counts(data, final),
                "cold": work_counts(mid, final),
                "valid_bytes": int(data[0][:, 3].sum()) + 4 * n,
                "input_sha256": sha256(
                    data[0].tobytes() + data[1].tobytes()
                ).hexdigest(),
            }
            for e in engines if idx % 2 == 0 else engines[::-1]:
                runs = Trials(e, n, rounds)
                runs.dispatch(data, mid, final, name)
                arenas = runs.pack(mid, image, name == "source")
                runs.resume(arenas, mid, final, name)
                del arenas
                row = {**metadata, **runs.record()}
                report["results"].append(row)
                print(
                    e.name,
                    name,
                    "median us",
                    row["median_us"],
                    file=sys.stderr,
                    flush=True,
                )
        if "counter" in names:
            actors = n // 64 * 64
            for row in stream(engines, actors, min(16, 2**20 // actors), rounds):
                report["results"].append(row)
                print(
                    row["engine"],
                    "mailbox",
                    row["hot"]["completed"],
                    "messages",
                    row["median_us"],
                    file=sys.stderr,
                    flush=True,
                )
    report["end"] = clocks()
    return report


def fresh(work):
    from build import resident_inputs

    return resident_inputs(work)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--backend", choices=("both", "cpu", "opencl", "cuda", "cubin"), default="both"
    )
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--actors", type=int, default=65536)
    ap.add_argument("--rounds", type=int, default=11)
    ap.add_argument(
        "--threads", type=int, default=min(64, len(os.sched_getaffinity(0)))
    )
    ap.add_argument("--cases", choices=CASES, nargs="+", default=CASES)
    args = ap.parse_args()
    if not 1 <= args.threads <= 256:
        ap.error("invalid thread count")
    with tempfile.TemporaryDirectory(prefix="form-warp-") as path:
        work = Path(path)
        packet = fresh(work)
        src = compiler_source(packet[0])
        if args.backend == "cubin":
            for sm in (89, 90, 120):
                code, log = cubin(src, sm)
                print(json.dumps({"sm": sm, "bytes": len(code), "ptxas": log}))
            return
        engines = []
        if args.backend in ("cpu", "both"):
            engines.append(CPU(src, work, args.threads))
        if args.backend in ("opencl", "both"):
            engines.append(OpenCL(src))
        if args.backend == "cuda":
            engines.append(CUDA(src))
        print(
            json.dumps(
                measure(
                    packet,
                    engines,
                    0 if args.check else args.rounds,
                    args.actors,
                    args.cases,
                )
            )
        )


if __name__ == "__main__":
    main()
