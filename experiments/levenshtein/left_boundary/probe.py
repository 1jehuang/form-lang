"""Generate independent driver instantiations; compare wall and cycles."""

import os
import sys
from pathlib import Path
from statistics import median
from subprocess import DEVNULL, check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[1]
REV = "3f86829"


def pinned(path):
    return check_output(
        ["git", "show", f"{REV}:experiments/levenshtein/{path}"], cwd=ROOT, text=True
    )


def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError(a)
    return s.replace(a, b)


def build(d):
    s = pinned("bench.cpp").split("int main(")[0]
    s = once(
        s,
        '#include "band/interval.hpp"',
        pinned("band/interval.hpp") + "\n" + (HERE / "advance.hpp").read_text(),
    )
    for name, offset, n in [
        ("packing/packing.hpp", "p", "3"),
        ("symmetry/cyclic.hpp", "b*64", "streams"),
    ]:
        body = (
            pinned(name)
            .replace("void packed9(", "template<int Mode=0> void packed9(")
            .replace("bool cyclic(", "template<int Mode=0> bool cyclic(")
        )
        body = once(body, "      Frontier edge;", "      Frontier edge; Advance left;")
        call = f"edge.cut(band,{offset},{n},carry,score,kernel.frontier)"
        use = f"left.update<3,Mode>(right,band,{offset},carry)"
        if n == "streams":
            use = f"(streams==3 ? {use} : right)"
        body = once(
            body,
            f"const auto [lo,hi,incoming] = {call};",
            f"auto right={call};\n        const auto [lo,hi,incoming] = {use};",
        )
        s = once(s, f'#include "{name}"', body)
    s = (
        s.replace("Ring ring = Ring::off>", "Ring ring = Ring::off, int Mode=0>")
        .replace("Ring ring=Ring::automatic>", "Ring ring=Ring::automatic, int Mode=0>")
        .replace("limit,subseq,ring>", "limit,subseq,ring,Mode>")
        .replace("packed9(w,i,kernel", "packed9<Mode>(w,i,kernel")
        .replace("cyclic(w,i,kernel", "cyclic<Mode>(w,i,kernel")
    )
    (d / "test.cpp").write_text(s + "\n" + (HERE / "trial.cpp").read_text())
    run(
        ["lake", "build", "FormLang.Experiments.MyersFused"],
        cwd=ROOT,
        check=True,
        stdout=DEVNULL,
    )
    run(["lake", "env", "lean", "--run", BASE / "Emit.lean", d], cwd=ROOT, check=True)
    run(
        [
            "g++",
            "-O3",
            "-std=c++20",
            "-mavx2",
            "-mpopcnt",
            "-DCOUNTER_SEARCH",
            "-I",
            BASE,
            "-Wl,-z,noexecstack",
            "test.cpp",
            BASE / "matrix/scalar.s",
            "sys_row.o",
            "asm_row.o",
            "native.s",
            "sys_simd.s",
            "asm_simd.s",
            "-o",
            "test",
        ],
        cwd=d,
        check=True,
    )


if __name__ == "__main__":
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        d = Path(tmp)
        build(d)
        for path in sys.argv[1:]:
            data = check_output([d / "test", path], text=True).splitlines()
            for mode in sorted({line.split()[0] for line in data}):
                group = [line.split() for line in data if line.split()[0] == mode]
                print(
                    Path(path).name,
                    mode,
                    median(float(x[1]) for x in group),
                    median(float(x[2].split("=")[1]) for x in group),
                    flush=True,
                )
