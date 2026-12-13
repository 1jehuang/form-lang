# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Search physical YMM assignments and dependency-safe instruction schedules."""

import argparse
import os
import random
import re
import sys
from pathlib import Path
from statistics import median
from subprocess import run

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tune import trial

from search import HERE, ROOT, History


def schedule(body, rng, mode):
    # Reorder register operations only. Memory accesses, scalar code, and
    # flags are barriers. Preserve RAW, WAR and WAW edges on full YMM regs.
    instructions = body.splitlines()
    registers = [re.findall(r"ymm\d+", line) for line in instructions]
    deps = []
    for j, regs in enumerate(registers):
        deps.append(
            {
                i
                for i, prev in enumerate(registers[:j])
                if prev[0] in regs or regs[0] in prev
            }
        )
    done = set()
    out = []
    while len(done) < len(instructions):
        ready = [j for j, need in enumerate(deps) if j not in done and need <= done]
        j = ready[-1] if mode == 1 else rng.choice(ready)
        done.add(j)
        out.append(instructions[j])
    return "\n".join(out) + "\n"


def candidate(text, seed, mode):
    rng = random.Random(seed)
    if mode:
        text = re.sub(
            r"(?:^vp(?:andn?|or|add[qwd]|srlq) ymm[^\n]+\n){2,}",
            lambda m: schedule(m[0], rng, mode),
            text,
            flags=re.MULTILINE,
        )
    # Permute entire register files including init and final extraction.
    # No vector arguments or vector returns in this ABI.
    regs = list(range(16))
    if seed:
        rng.shuffle(regs)
    return re.sub(r"\bymm(\d+)\b", lambda m: f"ymm{regs[int(m[1])]}", text)


def main(d, files):
    d.mkdir(exist_ok=True)
    run(["lake", "build", "FormLang.Experiments.MyersFused"], cwd=ROOT, check=True)
    run(["lake", "env", "lean", "--run", HERE / "Emit.lean", d], cwd=ROOT, check=True)
    text = (d / "native.s").read_text().split("# fused kernels", 1)[0]
    history = [History("register-search", f) for f in files]
    sources = {
        f"r{seed}s{mode}": candidate(text, seed, mode)
        for seed in range(12)
        for mode in range(3)
    }
    assert sources["r0s0"] == text
    order = list(sources)
    random.Random(91).shuffle(order)
    rows = trial(d, files, sources, "screen", history, order + order[::-1])

    def cycles(f, k):
        return median(
            c["cycles"] for file, key, ms, c in rows if file == f and key == k
        )

    winner = min(
        (k for k in order if k != "r0s0"),
        key=lambda k: sum(cycles(f, k) / cycles(f, "r0s0") for f in files),
    )
    rows = trial(
        d,
        files,
        {k: sources[k] for k in ["r0s0", winner]},
        "holdout",
        history,
        ["r0s0", winner, winner, "r0s0"] * 5,
    )
    for f in files:
        for k in ["r0s0", winner]:
            print(
                "HOLDOUT",
                f.name,
                k,
                cycles(f, k),
                median(ms for file, key, ms, c in rows if file == f and key == k),
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    main(args.scratch.resolve(), [p.resolve() for p in args.files])
