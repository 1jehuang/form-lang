"""Render all CPU timings from one complete matrix, batches and mask session."""

import json
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lev_history import LOG


def label(name):
    if name.startswith("Form ") and (name.endswith(" AVX2 Myers") or " batches ·" in name):
        return name + " (Super Optimization)"
    return name


def report(rows):
    if len({(r["run"], r["input_sha256"], r["cpu"], r["affinity"]) for r in rows}) != 1:
        raise ValueError("missing session or mixed benchmark conditions")
    main, sweep, retests, batches, skipped = (
        {},
        {},
        defaultdict(list),
        defaultdict(list),
        {},
    )
    ranking = []
    for r in rows:
        name = r["name"]
        if r.get("status") == "skipped":
            skipped[name] = r["reason"]
            continue
        if "kernel_ms" in r:
            continue  # GPU search is not an edit-distance timing.
        ms = r["median_ms"]
        if r["protocol"] == "mask-search":
            pair = r["variant"]
            if r["phase"] == "sweep":
                if pair in sweep:
                    raise ValueError("duplicate mask pair")
                sweep[pair] = ms
                trial = "sweep"
            else:
                retests[pair].append(ms)
                trial = f"retest {len(retests[pair])}"
            name = f"Form x86! {pair} · {trial}"
        elif r["protocol"] == "--batches":
            batches[name].append(ms)
            name = f"Form x86! {name} batches · run {len(batches[name])}"
        else:
            if name.startswith(("Sys", "asm!", "x86!")):
                name = "Form " + name
            main[name] = ms
        ranking.append((ms, name, r["n"]))
    # Older saved sessions precede vector support in Sys and asm!.
    simd = {"Form Sys AVX2 Myers", "Form asm! AVX2 Myers"}
    extended = bool(simd.intersection(main))
    if (
        (extended and not simd.issubset(main))
        or set(sweep) != {str((i, j)) for i in range(8) for j in range(8)}
        or sum(map(len, retests.values())) != 18
        or {k: len(v) for k, v in batches.items()} != {"fixed": 6, "planned": 6}
        or len(main) + len(skipped) != (27 if extended else 25) + int("Zig AVX2 Myers" in main)
        or len(ranking) != len(main) + 94
    ):
        raise ValueError("incomplete leaderboard")
    yield "# Levenshtein · all runs"
    yield f"{rows[0]['cpu']} · CPU {rows[0]['affinity']} · 72 words · 2,556 pairs · checksum 554,324"
    yield f"{len(main)} main entries + 64 mask trials + 18 retests + 12 batch runs = **{len(ranking)} timed groups**. Times in ms. Lower is better."
    yield "## Main leaderboard"
    yield "| Rank | Implementation | Median ms |"
    yield "|---:|---|---:|"
    for rank, (name, ms) in enumerate(
        sorted(main.items(), key=lambda item: item[1]), 1
    ):
        yield f"| {rank} | {label(name)} | {ms:.4f} |"
    for name, reason in skipped.items():
        yield f"| — | {name} | {reason} |"
    if extended:
        yield "\nAll three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs."
    if any(r.get("alphabet") == "interval-wildcards" for r in rows):
        yield "\nThe three main Form rows use a timed shared C++ driver with repeated-byte counting, a 16-lane wildcard subsequence certificate, skewed clipping and checked adaptive equal-length corridors. Failed certificates fall back to Myers. Historical mask trials use different controls."
    elif any(r.get("shortcut") == "unary" and r["protocol"] == "native" for r in rows):
        yield "\nThe three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed."
    if any(r.get("packing") == "overlapping-nine" for r in rows):
        yield "\nThe nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization."
    if any(r.get("profile") == "adaptive-movemask" for r in rows):
        yield "\nThe shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed."
    if any(r.get("corridor") == "half-length" for r in rows):
        yield "\nThe main Form paths now clip equal-length suffixes to an exact block corridor. Sweeps no longer visit every text byte. Full-sweep lower bounds apply only to the unclipped control."
    if any(r.get("frontier") == "score-excess" for r in rows):
        yield "\nThe Form equal-length suffix kernel tightens its right edge after each block using the minimum accumulated excess across all lanes. The original half-width fallback remains available."
    if any(r.get("stagger") == "four-to-one" for r in rows):
        yield "\nSingle-block Form kernels can process four unequal-length texts together. Each stream stops at its own endpoint, without padding. The held-out work trace checks that total vector steps are unchanged."
    if any(r.get("left") == "four-step" for r in rows):
        yield "\nThe shared Form driver also scans discarded carries to tighten the left edge of three-stream suffix batches. All four scan iterations are inside the timer."
    if "Rust (edlib)" in main:
        yield "\nRust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP."
    if "Rust AVX2 Myers" in main:
        yield "\nRust AVX2 Myers is a standalone Rust implementation. It times the repeated-byte shortcut, adaptive lane planning, profiles, SIMD sweeps and result assembly. Each of 33 measured outputs is checked pairwise against scalar DP."
    if "Zig AVX2 Myers" in main:
        yield "\nZig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline."
    yield "\nForm x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart."
    yield "## Form x86! · all 64 mask pairs (Super Optimization search)"
    asymmetric = any(r.get("recurrence") == "joint-control" for r in rows)
    if asymmetric:
        yield "Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons."
    if any(r.get("recurrence") == "joint" for r in rows):
        yield "The two horizontal masks now share a sum. (0, 0) uses the original Boolean chains on that new factorization, not the previous full recurrence. See joint/retest.py for the independent old-versus-new comparison."
    yield "Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation."
    yield "| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |"
    yield "|---:|" + "---:|" * 8
    for i in range(8):
        yield (
            f"| {i} | "
            + " | ".join(f"{sweep[str((i, j))]:.4f}" for j in range(8))
            + " |"
        )
    yield "\n## Retests and batch runs"
    reference = "symmetric control" if asymmetric else "current"
    yield f"Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, {reference} and sweep winner. If the winner duplicates either, all repeats are retained." + ("" if asymmetric else " Batch runs use both optimized masks.")
    yield "| Form x86! | Median of medians | Every run (ms) |"
    yield "|---|---:|---|"
    for name, values in [*retests.items(), *batches.items()]:
        yield (
            f"| {name} | {median(values):.4f} | "
            + ", ".join(f"{v:.4f}" for v in values)
            + " |"
        )
    yield "\n## Combined ranking · every timed group"
    yield "Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups."
    yield "| Rank | Implementation / trial | Median ms | Calls | Order |"
    yield "|---:|---|---:|---:|---:|"
    for rank, (order, (ms, name, n)) in enumerate(
        sorted(enumerate(ranking, 1), key=lambda x: x[1][0]), 1
    ):
        yield f"| {rank} | {label(name)} | {ms:.6f} | {n} | {order} |"
    yield f"\nHistory session: `{rows[0]['run']}`. GPU screening time is excluded because it does not compute edit distances."


if __name__ == "__main__":
    with LOG.open() as f:
        session = [row for row in map(json.loads, f) if row["run"] == sys.argv[1]]
    previous = ""
    for line in report(session):
        if (
            line
            and not line.startswith("\n")
            and previous
            and not (line.startswith("|") and previous.startswith("|"))
        ):
            print()
        print(line)
        previous = line
