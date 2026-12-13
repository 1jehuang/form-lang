"""Paired tests of the posterior bound; pin the pre-change driver."""

import os
import sys
from pathlib import Path
from statistics import median
from subprocess import DEVNULL, check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[1]


LEFT = "--left" in sys.argv


def src(file):
    return check_output(
        [
            "git",
            "show",
            ("de7d647" if LEFT else "12cf30d") + ":experiments/levenshtein/" + file,
        ],
        text=True,
        cwd=ROOT,
    )


def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError(a)
    return s.replace(a, b)


def generate_left(d):
    code = once(
        src("bench.cpp"),
        "  bool frontier = false;",
        "  bool frontier = false; int policy=0;",
    )
    code = once(
        code,
        '#include "band/interval.hpp"',
        src("band/interval.hpp") + "\n" + (HERE / "left.hpp").read_text(),
    )
    for name, offset, streams in [
        ("packing/packing.hpp", "p", "3"),
        ("symmetry/cyclic.hpp", "b*64", "streams"),
    ]:
        body = once(
            src(name), "      Frontier edge;", "      Frontier edge; Left left;"
        )
        call = f"edge.cut(band,{offset},{streams},carry,score,kernel.frontier)"
        body = once(
            body, call, f"left.trim({call},band,{offset},{streams},carry,kernel.policy)"
        )
        code = once(code, f'#include "{name}"', body)
    (d / "probe.cpp").write_text(code)


def generate(d):
    code = once(
        src("bench.cpp"),
        "  bool alphabet = false;",
        "  bool alphabet = false; int policy=0;",
    )
    code = once(
        code,
        '#include "band/interval.hpp"',
        src("band/interval.hpp") + "\n" + (HERE / "edge.hpp").read_text(),
    )
    for name, offset, streams in [
        ("packing/packing.hpp", "p", "3"),
        ("symmetry/cyclic.hpp", "b*64", "streams"),
    ]:
        body = once(
            src(name), "    do {", "    EdgeCut edge;\n    do {\n      edge=EdgeCut{};"
        )
        body = once(
            body,
            "      }\n    } while (band.retry(score," + streams + "));",
            f"""        if(kernel.policy>=10 && band.radius<len/2) edge.check(len,min(len,{offset}+64),{streams},score);
      }}
    }} while (kernel.policy>=10 ? edge.retry(band,score,{streams}) : band.retry(score,{streams}));""",
        )
        call = f"corridor(len,{offset},{streams},carry,band.radius)"
        body = once(
            body,
            call,
            f"kernel.policy ? edge.cut(len,{offset},{streams},carry,band.radius,score,kernel.policy) : {call}",
        )
        code = once(code, f'#include "{name}"', body)
    (d / "probe.cpp").write_text(code)


def race(d, paths):
    generate_left(d) if LEFT else generate(d)
    run(
        ["lake", "build", "FormLang.Experiments.MyersFused"],
        cwd=ROOT,
        check=True,
        stdout=DEVNULL,
    )
    run(["lake", "env", "lean", "--run", BASE / "Emit.lean", d], cwd=ROOT, check=True)
    modes = [0, 1, 2, 4, 8, 16] if LEFT else [0, 1, 2, 3, 4, 18, 26, 34, 42]
    (d / "variants.hpp").write_text(
        "const Kernel variants[] = {"
        + ",".join(f"[]{{auto k=nativeCode;k.policy={m};return k;}}()" for m in modes)
        + "};"
    )
    run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-mavx2",
            "-mpopcnt",
            "-DMASK_SEARCH",
            "-DCOUNTER_SEARCH",
            "-I",
            BASE,
            "-Wl,-z,noexecstack",
            "probe.cpp",
            BASE / "matrix/scalar.s",
            "sys_row.o",
            "asm_row.o",
            "native.s",
            "sys_simd.s",
            "asm_simd.s",
            "-o",
            "probe",
        ],
        cwd=d,
        check=True,
    )
    order = (list(range(len(modes))) + list(reversed(range(len(modes))))) * 4
    for path in paths:
        rows = check_output(
            [d / "probe", path],
            input="".join(f"{i} {g}\n" for g in (99, 0) for i in order),
            text=True,
        ).splitlines()
        print(rows[0])
        for i, mode in enumerate(modes):
            wall = [
                float(x.split()[4])
                for j, x in zip(order, rows[1 : 1 + len(order)], strict=True)
                if i == j
            ]
            ticks = [
                float(x.split()[0].split("=")[1])
                for j, x in zip(order, rows[1 + len(order) :], strict=True)
                if i == j
            ]
            print(mode, median(wall), median(ticks), flush=True)


if __name__ == "__main__":
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        race(Path(tmp), [x for x in sys.argv[1:] if x != "--left"])
