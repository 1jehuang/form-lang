"""Untimed dispatch accounting, proof-backed capacity bounds and separate timing evidence."""

import hashlib
import json
import math
import os
import re
import subprocess
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
STREAMS = {"lev": 1, "pair": 2, "triple": 3, "quad": 4, "windows": 3}
SURFACES = ("Sys", "asm!", "x86!")


def read_trace(text):
    header, *lines = text.splitlines()
    traces = {}
    current = None
    for line in lines:
        if line.startswith("surface "):
            name = line.split()[1]
            if name in traces:
                raise ValueError("duplicate surface")
            current = traces[name] = {}
        else:
            symbol, calls, iterations = line.split()
            if (
                current is None
                or symbol in current
                or min(int(calls), int(iterations)) < 0
                or (not symbol.startswith("stagger_") and int(calls)>int(iterations))
                or (int(calls) == 0 and int(iterations) != 0)
            ):
                raise ValueError(f"invalid trace: {line}")
            current[symbol] = (int(calls), int(iterations))
    if set(traces) != set(SURFACES) or any(x != traces["Sys"] for x in traces.values()):
        raise ValueError("surface dispatch traces disagree")
    return tuple(map(int, header.split())), traces["Sys"]


def account(trace, *, clipped=False):
    totals = Counter()
    for name, (calls, iterations) in trace.items():
        if name.startswith("stagger_"):
            phase=int(name[-1])
            totals["steps"]+=phase*iterations
            totals["stagger_steps"]+=phase*iterations
            if phase==4:
                totals["calls"]+=calls
                totals["stagger_calls"]+=calls
            continue
        totals["calls"] += calls
        if name.startswith("fused"):
            blocks = int(name[5:])
            totals["steps"] += blocks * iterations
            totals["register"] += (blocks - 1) * iterations
            continue
        kind, stage = name.split("_", 1)
        work = STREAMS[kind] * iterations
        totals["steps"] += work
        if stage in ("first", "next"):
            totals["outgoing"] += work
        if stage in ("next", "next_last"):
            totals["incoming"] += work
        if kind == "windows":
            totals["windows"] += work
    # Clipped tiles may drop old carries on the left and add +1s on the
    # right. Neither read nor write counts are logical handoffs here.
    if clipped:
        return totals
    if totals["incoming"] != totals["outgoing"]:
        raise ValueError("unbalanced carry count")
    totals["handoffs"] = totals["register"] + totals["incoming"]
    totals["weighted"] = 3252*totals["steps"] + 1782*totals["handoffs"]
    totals["joint"] = totals["steps"] + totals["handoffs"]
    return totals


def disassembly(obj, trace):
    # Every timed text is nonempty. Entry and epilogue execute once per call,
    # loop once per input byte. Count internal alignment nops, not inter-function gaps.
    text = subprocess.check_output(
        ["objdump", "-d", "-M", "intel", "--no-show-raw-insn", obj], text=True
    )
    sections = {}
    for line in text.splitlines():
        if m := re.fullmatch(r"[0-9a-f]+ <(\w+)>:", line):
            current = sections[m[1]] = []
        elif m := re.match(r"\s*[0-9a-f]+:\s+(.+)", line):
            current.append(m[1].strip())
    opcodes = Counter()

    def count(lines, repetitions):
        for line in lines:
            opcodes[line.split()[0]] += repetitions

    loads = stores = lookups = 0
    for name, (calls, iters) in trace.items():
        if name.startswith("stagger_"):
            root,phase=name.rsplit("_p",1)
            n=int(phase)
            entry=sections[root if n==4 else f"{root}_p{n+1}_done"]
            loop=sections[name+"_loop"]
            if not entry[-1].endswith(f"<{name}_done>") or not loop[-1].endswith(f"<{name}_loop>"):
                raise ValueError("unexpected staggered branch")
            count(entry, calls)
            count(loop, iters)
            lookups+=iters*sum(line.startswith("vmovdq") and "[rdx+" in line for line in loop)
            if n==1:
                end = sections[name+"_done"]
                count(end[:end.index("ret") + 1], calls)
            continue
        exit_label = name + ("_end" if name.startswith("fused") else "_done")
        entry, loop, end = (
            sections[name],
            sections[name + "_loop"],
            sections[exit_label],
        )
        end = end[: end.index("ret") + 1]
        branches = [
            line
            for line in entry + loop + end
            if line.startswith(("j", "call", "loop"))
        ]
        if (
            len(branches) != 2
            or not branches[0].startswith("je ")
            or not branches[0].endswith(f"<{exit_label}>")
            or not branches[1].startswith("jne ")
            or not branches[1].endswith(f"<{name}_loop>")
        ):
            raise ValueError(f"unrecognized loop: {name}")
        count(entry + end, calls)
        count(loop, iters)
        for line in loop:
            if line.startswith("vmovdq") and "[rdx+" in line:
                lookups += iters
            if line.startswith("vmovdq") and "[rcx" in line:
                if line.split()[1] == "YMMWORD":
                    stores += iters
                else:
                    loads += iters
    return opcodes, lookups, loads, stores


def capacity_report(opcodes, read_bytes, write_bytes):
    logic = sum(opcodes[k] for k in ("vpand", "vpandn", "vpor", "vpxor"))
    cuts = [
        ("Architectural instructions", sum(opcodes.values()), 8),
        ("Packed Boolean instructions", logic, 4),
        ("Profile + carry load bytes", read_bytes, 96),
        ("Carry store bytes", write_bytes, 64),
        ("Combined operand bytes", read_bytes + write_bytes, 128),
    ]
    raw = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "Capacity.lean",
         *(f"{d}:{w}" for _, d, w in cuts)], text=True)
    floors = list(map(int, raw.split()))
    expected = [(d + w - 1) // w for _, d, w in cuts]
    if floors != expected + [max(expected)]:
        raise ValueError("inconsistent Lean capacity result")
    yield "## Conditional cycle floors for the fixed kernel trace\n"
    yield "Illustrative caps only, not verified CPU limits. Assume each counted unit consumes a slot in the measured window.\n"
    yield "| Resource | Demand | Assumed cap/cycle | Minimum cycles |"
    yield "|---|---:|---:|---:|"
    for (label, demand, width), floor in zip(cuts, floors[:-1], strict=True):
        yield f"| {label} | {demand:,} | {width} | {floor:,} |"
    yield f"\n**Joint floor: {floors[-1]:,} cycles** (maximum, not sum). Exact only for independent slot budgets (`TraceCapacity.exact_bound`)."
    yield "Boolean counts cover VPAND, VPANDN, VPOR and VPXOR. Operand bytes are not DRAM traffic. This does not bound alternative algorithms or establish a wall-time gap.\n"


def bounds(lengths, d, metrics):
    file = d / "lengths"
    file.write_text("".join(f"{n}\n" for n in lengths))
    raw = subprocess.check_output(
        [
            "lake",
            "env",
            "lean",
            "--run",
            HERE / "Bounds.lean",
            file,
            str(metrics["steps"]),
            str(metrics["handoffs"]),
        ],
        text=True,
    )
    values = {}
    for line in raw.splitlines():
        key, *counts = line.split()
        values[key] = tuple(map(int, counts))
    return values


def verify(lengths, limits, metrics):
    # Independent check on the Lean evaluator's inputs, rounding and directions.
    def work(a, b):
        bits = max(16, 1 << (a - 1).bit_length()) if a <= 32 else 64 * ((a + 63) // 64)
        return bits * b, ((a - 1) // 64) * b

    sums = Counter()
    fixed = Counter()
    for a, b in combinations(lengths, 2):
        x, y = work(a, b)
        u, v = work(b, a)
        fixed["steps"] += x
        fixed["handoffs"] += y
        fixed["weighted"] += 3252*x + 1782*64*y
        sums["weighted"] += min(3252*x+1782*64*y,3252*u+1782*64*v)
        fixed["joint"] += x + 64 * y
        sums["steps"] += min(x, u)
        sums["handoffs"] += min(y, v)
        sums["joint"] += min(x + 64 * y, u + 64 * v)
    resources = [("steps", 256), ("handoffs", 4), ("joint", 256)]
    if "weighted" in limits:
        resources.append(("weighted", 256))
    for k,w in resources:
        low = (sums[k] + w - 1) // w
        if (
            limits[k] != (sums[k], low, metrics[k] - low, (fixed[k] + w - 1) // w)
            or metrics[k] < limits[k][3]
        ):
            raise ValueError(f"inconsistent {k} floor, trace or demand")


def timings(log, run, digest):
    hits = {}
    with log.open() as f:
        for row in map(json.loads, f):
            if row["run"] != run or row["protocol"] != "native":
                continue
            surface = row["name"].split()[0]
            if row["name"] != surface + " AVX2 Myers" or surface not in SURFACES:
                continue
            if (
                row["input_sha256"] != digest
                or row["validation"] != "pairwise DP"
                or row["n"] != 33
                or surface in hits
            ):
                raise ValueError("mismatched timing evidence")
            hits[surface] = row
    if (
        set(hits) != set(SURFACES)
        or len({(r["affinity"], r["cpu"], r["commit"]) for r in hits.values()}) != 1
    ):
        raise ValueError("missing or mixed timing evidence")
    return hits


def gap_row(label, actual, minimum):
    if actual < minimum:
        raise ValueError("below floor")
    gap = actual - minimum
    pct = f"{100 * gap / actual:.2f}%" if actual else "n/a"
    return f"| {label} | {actual:,} | {minimum:,} | {gap:,} | {pct} |"


def check_trial(trace, active, n):
    """Only one complete long-suffix rotation may be retried."""
    if trace.keys() != active.keys():
        raise ValueError("missing kernel")
    extra = {}
    for name, (calls, steps) in trace.items():
        fresh, work = active[name]
        delta = fresh - calls
        if not 0 <= delta <= calls or work > steps + delta*n:
            raise ValueError("invalid corridor/control comparison")
        if delta:
            extra[name] = delta
    if not extra:
        return
    if n >= 512:
        for kind in ("windows", "triple", "quad"):
            if extra == {kind+"_first": 1, kind+"_next": (n+63)//64-2, kind+"_next_last": 1}:
                return
    raise ValueError("unexpected trial replay")


def check_alphabet(before, after, longest):
    if before.keys()!=after.keys():
        raise ValueError("missing alphabet kernel")
    for name,(calls,work) in before.items():
        fresh,steps=after[name]
        if (calls,work)==(fresh,steps):
            continue
        if not name.endswith("_short16") or fresh>=calls or work-steps!=(calls-fresh)*longest:
            raise ValueError("unexpected alphabet trace difference")


def check_frontier(fixed, active):
    # The two trials accept exactly when the true distance fits the same
    # budget. Only the number of columns visited can change, not retries.
    if fixed.keys() != active.keys():
        raise ValueError("missing frontier kernel")
    for name, (calls, steps) in fixed.items():
        fresh, work = active[name]
        if calls != fresh or work > steps:
            raise ValueError("unexpected frontier replay or extra work")
        if work != steps and not name.startswith(("windows_", "triple_", "quad_")):
            raise ValueError("unexpected frontier dispatch")


def check_stagger(equal, active):
    if equal.keys()!=active.keys():
        raise ValueError("missing stagger kernel")
    for width, stage in [(64,"first_last"),(32,"short32"),(16,"short16")]:
        removed=0
        for kind, streams in STREAMS.items():
            if kind=="windows": continue
            name=kind+"_"+stage
            removed+=streams*(equal[name][1]-active[name][1])
        phases=[active[f"stagger_{width}_p{n}"] for n in range(1,5)]
        if len({count for count,_ in phases})!=1 or sum((k+1)*it for k,(_,it) in enumerate(phases))!=removed:
            raise ValueError("stagger did not conserve per-lane byte work")
    for name in equal:
        if not name.startswith("stagger_") and (name.startswith("windows_") or not name.endswith(("_first_last","_short32","_short16"))) and equal[name]!=active[name]:
            raise ValueError("unrelated dispatch change")


def report(fixture, d, log=None, run=None):
    words = sorted(fixture.read_bytes().split(), key=len)
    digest = hashlib.sha256(b"\n".join(words)).hexdigest()
    lengths = [len(w) for w in words if len(set(w)) > 1]
    header, trace = read_trace((d / "trace.txt").read_text())
    n, pairs, checksum = header
    if n != len(words) or pairs != math.comb(n, 2):
        raise ValueError("input mismatch")
    remaining = math.comb(len(lengths), 2)
    metrics = account(trace)
    fresh_header, corridor = read_trace((d / "corridor.txt").read_text())
    fixed_header, fixed = read_trace((d / "fixed.txt").read_text())
    equal_header, equal = read_trace((d / "equal.txt").read_text())
    right_header, right = read_trace((d / "right-only.txt").read_text())
    active_header, active = read_trace((d / "active.txt").read_text())
    if not header == fresh_header == fixed_header == equal_header == right_header == active_header:
        raise ValueError("input mismatch between traces")
    check_trial(trace, corridor, max(lengths, default=0))
    check_alphabet(corridor,fixed,max(lengths,default=0))
    check_frontier(fixed,equal)
    check_stagger(equal,right)
    check_frontier(right,active)
    scans = [int(v) for v in (d / "slide-slots.txt").read_text().splitlines()]
    if len(scans) != 3 or len(set(scans)) != 1 or scans[0] < 0:
        raise ValueError("inconsistent left-scan traffic")
    right_only = account(right, clipped=True)
    prior = account(fixed,clipped=True)
    clipped = account(corridor,clipped=True)
    measured = account(active, clipped=True)
    opcodes, lookups, loads, stores = disassembly(d / "native.o", active)
    inst = sum(opcodes.values())
    if (lookups, loads, stores) != (
        measured["steps"],
        2 * measured["incoming"],
        2 * measured["outgoing"],
    ):
        raise ValueError("disassembly does not match block accounting")
    floors = bounds(lengths, d, metrics)
    verify(lengths, floors, metrics)
    yield "# Levenshtein · resource gaps\n"
    yield f"{n} words · {pairs:,} pairs · checksum {checksum:,} · ordered input `{digest[:12]}`\n"

    yield f"All three surfaces matched scalar DP and produced identical dispatch traces and {(d / 'native.bin').stat().st_size:,}-byte kernel sections. The driver resolves {pairs - remaining:,} repeated-byte pairs separately. The full control models the remaining **{remaining:,} pairs**.\n"
    yield "## Active algorithm vs full-sweep control\n"
    yield "| Resource | Full control | Corridor | + Alphabet | + Right | + Left | Total saved |"
    yield "|---|---:|---:|---:|---:|---:|---:|"
    for key, name in [
        ("steps", "Vector block-steps"),
        ("windows", "Of which: nine-word windows"),
        ("incoming", "External carry slots read"),
        ("outgoing", "External carry slots written"),
    ]:
        yield f"| {name} | {metrics[key]:,} | {clipped[key]:,} | {prior[key]:,} | {right_only[key]:,} | {measured[key]:,} | {metrics[key] - measured[key]:,} |"
    yield f"\nStaggered single-block dispatch: {measured['stagger_calls']} calls interleaved {measured['stagger_steps']:,} vector steps across unequal lengths. The equal-only trace confirms identical work per lane width."
    yield f"\nThe alphabet certificate avoided {clipped['steps']-prior['steps']:,} additional Myers steps. Its own C++ SIMD scan costs time but is not a Myers block-step. The full control has neither shortcut."
    yield f"\nThe right frontier reuses already computed lane scores (`MyersFrontier.block_certificate`) and avoids {prior['steps']-right_only['steps']:,} more vector steps."
    yield f"\nThe left cut (`MyersLeftEdge.trial`) avoids {right_only['steps']-measured['steps']:,} more vector steps. The timed C++ scan additionally reads {scans[0]:,} carry slots ({64*scans[0]:,} operand bytes, outside the assembly counts). The retry threshold is unchanged."
    yield "\nThe corridor skips diagonal edges provably unnecessary for equal-length pairs (`MyersHamming.checked_trial`) and skewed groups (`MyersSkew.forward_tile_exact`); rejected trials count as work. Full-sweep floors below apply **only to the separately traced control**, not to the corridor. The active algorithm's unrestricted optimality gap is unknown.\n"
    yield "## Full-sweep capacity model (control only)\n"
    yield "| Resource | Counted | Lower bound | Maximum reduction | Share of count |"
    yield "|---|---:|---:|---:|---:|"
    for k, label in [
        ("steps", "Vector block-steps"),
        ("handoffs", "Logical vector handoffs"),
        ("joint", "Joint score (one point each)"),
        ("weighted", "Calibrated score (milli-points)"),
    ]:
        yield gap_row(label, metrics[k], floors[k][1])
    yield "\nThese are **upper bounds on removable work**, not predicted speedups. They assume a complete padded Myers sweep for each remaining pair, no sharing or additional shortcuts, and arbitrary repacking. A step updates 256 bits for one text byte. One handoff transfers up to four lanes across a block boundary, including register transfers.\n"
    yield "Weights: 3.252 points per block-step and 1.782 per boundary, from a four-stream 750-byte CPU 3 calibration. These are fixed modeling weights, not a cycle bound or a speedup prediction.\n"
    yield f"Lean demand: {floors['steps'][0]:,} padded bit-updates and {floors['handoffs'][0]:,} lane handoffs. Each row minimizes pair orientation independently. The joint row requires one direction per pair, so the individual gaps cannot be added.\n"
    if remaining:
        yield "## Where to look next\n"
        yield "| Resource | Shorter-pattern floor | Slack with direction fixed | Further relaxation from reversing pairs |"
        yield "|---|---:|---:|---:|"
        for k, label in [
            ("steps", "Vector block-steps"),
            ("handoffs", "Logical handoffs"),
            ("joint", "Joint score"),
            ("weighted", "Calibrated milli-points"),
        ]:
            _, minimum, _, fixed = floors[k]
            yield f"| {label} | {fixed:,} | {metrics[k] - fixed:,} | {fixed - minimum:,} |"
        yield "\nFixed direction means the shorter word is always the pattern. The last column is a difference between bounds, **not** a guaranteed saving. Mixing orientations can increase profile and scheduling costs.\n"
    if metrics["windows"]:
        length = lengths[-1]
        blocks = (length + 63) // 64
        if lengths[-9:] != [length] * 9 or metrics["windows"] != 9 * length * blocks:
            raise ValueError("unexpected window dispatch")
        yield "## Nine-word subproblem (full control only)\n"
        yield (
            f"The last nine words have {length:,} bytes each. The full control meets its restricted floor. The corridor relaxes the full-sweep assumption.\n"
            if remaining > 36
            else "These 36 pairs already meet their block-step floor.\n"
        )
        yield "| Resource | Counted | Lower bound | Maximum reduction | Share of count |"
        yield "|---|---:|---:|---:|---:|"
        yield gap_row(
            "Logical four-pair rounds", metrics["windows"] // (length * blocks), 9
        )
        yield gap_row(
            "Full-sweep vector block-steps", metrics["windows"], 9 * length * blocks
        )
        yield gap_row(
            "Steps outside that suffix",
            metrics["steps"] - metrics["windows"],
            floors["steps"][1] - metrics["windows"],
        )
        yield "\nThe first bound is minimax even for distinct nonconstant equal-length words with **only pair-distance queries** (`MyersOracle.nine`). The second assumes full sweeps of 36 pairs in 64-bit lanes. The outside row excludes these pairs from both the count and the demand. Neither proves that a byte-reading CPU program must do this work. These steps are already in the totals above.\n"
    yield "## Local certificate, not an additive CPU bound\n"
    yield "The isolated vertical transfer needs **3 Boolean gates and uses 3** (zero gap). This counts AND, OR, XOR and ANDNOT with the merged match bit supplied, not the whole Myers recurrence. See `MyersEncoding.no_two`, `witnesses` and `verticalPacked`.\n"
    yield "## Active algorithm: observations without a certified hardware floor\n"
    yield "| Resource | Observed or reconstructed | Optimality gap |"
    yield "|---|---:|---|"
    yield f"| Assembly kernel invocations | {measured['calls']:,} | Unknown |"
    yield f"| Assembly instructions, kernels only | {inst:,} | Unknown |"
    yield f"| Profile bytes loaded | {32 * lookups:,} | Unknown |"
    yield f"| Carry bytes loaded + stored | {32 * (loads + stores):,} | Unknown |"
    yield f"| Register-only handoffs | {measured['register']:,} | Unknown |"
    yield "| End-to-end CPU cycles | Not measured here | Unknown |"
    if run:
        hits = timings(log, run, digest)
        for key, r in hits.items():
            yield f"| {key} AVX2 median | {1000 * r['median_ms']:.3f} µs | Unknown |"
        r = hits["Sys"]
        yield f"\nTiming source: `{run}`, core {r['affinity']}, 33 calls per surface, revision `{(r['commit'] or 'unknown')[:9]}`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.\n"
    else:
        yield "| End-to-end time | No session selected | Unknown |\n"
    yield "Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.\n"
    yield f"Kernel SHA-256: `{hashlib.sha256((d / 'native.bin').read_bytes()).hexdigest()}`\n"
    yield from capacity_report(opcodes, 32 * (lookups + loads), 32 * stores)
    yield "Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end."


if __name__ == "__main__":
    print(
        "\n".join(
            report(
                Path(sys.argv[1]),
                Path(sys.argv[2]),
                Path(os.environ.get("LEV_HISTORY", HERE.parent / "history.jsonl")),
                os.environ.get("LEV_PARENT_RUN"),
            )
        )
    )
