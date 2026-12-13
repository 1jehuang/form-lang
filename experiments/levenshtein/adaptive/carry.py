"""Compare carry-critical paths using the current clipped driver."""

import os
from pathlib import Path
import re
from statistics import median
import sys

from normalized import normalized
from subprocess import run, check_output, DEVNULL
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]


def change(source, mode):
    # Only blocks sending a carry. Keep the unshifted negative mask off
    # the loop dependency chain, recovering the shifted bits via parity.
    pattern = re.compile(
        r"vpand ymm5, ymm2, (ymm\d+)\n"
        r"vpor ymm6, \1, ymm2\nvpaddq ymm4, ymm5, \1\n"
        r"vpor ymm6, ymm6, ymm4\nvpandn ymm4, ymm4, \1\n"
        r"vpandn ymm6, (ymm\d+), ymm6\nvpor ymm5, ymm5, ymm4\n"
        r"vpsrlq (ymm\d+), ymm6, 63\nvpsrlq (ymm\d+), ymm5, 63\n"
        r"vmovdqu \[rcx\], \3\nvmovdqu \[rcx\+32\], \4\n"
        r"vpaddq ymm6, ymm6, ymm6\nvpaddq ymm5, ymm5, ymm5"
    )

    def replace(match):
        p, m, hi, lo = match.groups()
        lines = match[0].splitlines()
        if mode & 1:
            # YMM15 is dead after register initialization. The temporary
            # must survive until the shifted negative mask is consumed.
            lines.insert(3, f"vpandn ymm15, ymm2, {p}")
            lines.insert(5, "vpxor ymm15, ymm15, ymm4")
            lines.pop()
        if mode & 2:
            lines = [s for s in lines if not s.startswith("vpsrlq")]
            lines[-(2 if mode & 1 else 3)] = "vmovdqu [rcx+32], ymm5"
            lines[-(3 if mode & 1 else 4)] = "vmovdqu [rcx], ymm6"
        return "\n".join(lines)

    chunks = source.split(".globl ")
    count = 0
    for i, chunk in enumerate(chunks):
        if chunk.startswith("fused"):
            continue
        chunk, n = pattern.subn(replace, chunk)
        if n and mode & 1:
            chunk = chunk.replace("vpor ymm5, ymm5, ymm13", "vpor ymm15, ymm15, ymm13")
            chunk = chunk.replace(", ymm5, ymm3", ", ymm15, ymm3")
        if mode & 2:
            read = "vmovdqu ymm13, [rcx+32]"
            chunk = chunk.replace(
                read, read + "\nvpsrlq ymm14, ymm14, 63\nvpsrlq ymm13, ymm13, 63"
            )
        chunks[i] = chunk
        count += n
    assert count == 26
    return ".globl ".join(chunks)


def bench(d, paths):
    run(
        ["lake", "build", "FormLang.Experiments.MyersFused"],
        cwd=ROOT,
        check=True,
        stdout=DEVNULL,
    )
    run(["lake", "env", "lean", "--run", HERE / "Emit.lean", d], cwd=ROOT, check=True)
    asm = normalized((d / "native.s").read_text())
    driver = (HERE / "bench.cpp").read_text()
    decl = driver.split('extern "C" {', 1)[1].split("}", 1)[0]
    table = driver.split("constexpr Kernel nativeCode", 1)[1].split(";", 1)[0]
    assert change(asm, 2) == (d / "native.s").read_text()
    modes = [2, 0] if os.getenv("RETEST") else [0, 1, 2, 3]
    combined = bool(os.getenv("COMBINED"))
    if combined:
        # Reinsert the former fixed safe radius only in the scratch driver.
        modes = [2, 0] if os.getenv("RETEST") else [0, 2]
        driver = driver.replace(
            "bool clip = false;", "bool clip = false; bool fixed = false;"
        )
        for path in ["packing/packing.hpp", "symmetry/cyclic.hpp"]:
            header = (
                (HERE / path)
                .read_text()
                .replace(
                    "Band band(len,kernel.clip);",
                    "Band band(len,kernel.clip); if (kernel.fixed) band.radius=len/2;",
                )
            )
            driver = driver.replace(f'#include "{path}"', header)
    (d / "runner.cpp").write_text(driver)
    with (d / "trial.s").open("w") as out, (d / "variants.hpp").open("w") as hdr:
        kernels = []
        for i in modes:

            def rename(s):
                return re.sub(
                    r"\b(lev_|pair_|triple_|quad_|windows_|fused\d)", rf"t{i}_\1", s
                )

            print(rename(change(asm, i)), file=out)
            print('extern "C" {', rename(decl), "}", file=hdr)
            variant = rename(table)
            if combined and i == 0:
                variant = variant[:-1] + ",true}"
            kernels.append(variant)
        print("const Kernel variants[] = {" + ",".join(kernels) + "};", file=hdr)
    run(
        [
            "g++",
            "-O3",
            "-std=c++20",
            "-mavx2",
            "-mpopcnt",
            "-DMASK_SEARCH",
            "-DCOUNTER_SEARCH",
            "-I",
            d,
            "-Wl,-z,noexecstack",
            "-I",
            HERE,
            "runner.cpp",
            HERE / "matrix/scalar.s",
            "sys_row.o",
            "asm_row.o",
            "native.s",
            "sys_simd.s",
            "asm_simd.s",
            "trial.s",
            "-o",
            "race",
        ],
        cwd=d,
        check=True,
    )
    order = (list(range(len(modes))) + list(reversed(range(len(modes))))) * 4
    for path in paths:
        rows = check_output(
            [d / "race", path],
            input="".join(f"{i} {g}\n" for g in (99, 0) for i in order),
            text=True,
        ).splitlines()
        print(rows[0])
        for i, mode in enumerate(modes):
            wall = [
                float(row.split()[4])
                for j, row in zip(order, rows[1 : 1 + len(order)], strict=True)
                if i == j
            ]
            ticks = [
                float(row.split()[0].split("=")[1])
                for j, row in zip(order, rows[1 + len(order) :], strict=True)
                if i == j
            ]
            print(mode, median(wall), median(ticks), flush=True)


if __name__ == "__main__":
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    with TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        bench(Path(tmp), sys.argv[1:])
