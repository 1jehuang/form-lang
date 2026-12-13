"""Run matched variants in scratch against the same pinned full benchmark."""

from pathlib import Path
from subprocess import run, check_output, DEVNULL
from statistics import median
from tempfile import TemporaryDirectory
import os
import sys
from normalized import normalized

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
REV = "2c14974"


def original(file):
    return check_output(
        ["git", "show", f"{REV}:experiments/levenshtein/{file}"], cwd=ROOT, text=True
    )


def edit(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)


def prepare(d):
    src = original("bench.cpp")
    src = edit(
        src, "  bool clip = false;", "  bool clip = false;\n  unsigned policy = 0;"
    )
    interval = edit(
        original("band/interval.hpp"), "bool clip)", "bool clip, size_t radius)"
    )
    interval = edit(interval, "  const size_t radius=n/2;", "")
    src = edit(
        src,
        '#include "band/interval.hpp"',
        interval + "\n" + (HERE / "adaptive/budget.hpp").read_text(),
    )
    for packed, file in [(True, "packing/packing.hpp"), (False, "symmetry/cyclic.hpp")]:
        code = original(file)
        streams = "3" if packed else "streams"
        pat = "w[at(t+k)].data()" if packed else "w[pattern[k]].data()"
        txt = "w[at(4+t)].data()" if packed else "text[t]"
        marker = "    int score["
        pre = f"""    size_t radius = len/2;
    if (kernel.clip && kernel.policy == 1) {{
      size_t common = len;
      for (size_t t=0; t<{streams}; ++t)
        for (size_t k=0; k<4; ++k)
          common = min(common, matches({pat}, {txt}, len));
      radius = (len-common)/2;
    }}
    if (kernel.clip && kernel.policy >= 2) radius = len*kernel.policy/100;
    for (;;) {{
"""
        code = edit(code, marker, pre + marker)
        code = edit(code, "carry,kernel.clip);", "carry,kernel.clip,radius);")
        code = edit(
            code,
            "    for (size_t t=0; t<" + streams + "; ++t) {\n      size_t j",
            f"""    bool valid = true;
    if (radius < len/2 && kernel.policy >= 2)
      for (size_t t=0; t<{streams}; ++t)
        for (int delta : score[t]) valid &= int(len)+delta <= int(2*radius+1);
    if (!valid) {{ radius=len/2; continue; }}
    for (size_t t=0; t<{streams}; ++t) {{
      size_t j""",
        )
        end = "  }\n}" if packed else "  }\n  return true;"
        code = edit(code, end, "    break;\n    }\n" + end)
        src = edit(src, f'#include "{file}"', code)
    (d / "driver.cpp").write_text(src)


def race(d, paths):
    prepare(d)
    run(
        ["lake", "build", "FormLang.Experiments.MyersFused"],
        cwd=ROOT,
        check=True,
        stdout=DEVNULL,
    )
    run(["lake", "env", "lean", "--run", HERE / "Emit.lean", d], cwd=ROOT, check=True)
    source = d / "native.s"
    source.write_text(normalized(source.read_text()))
    modes = [0, 1, 47, 46, 45, 44]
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
            HERE,
            "-Wl,-z,noexecstack",
            "driver.cpp",
            HERE / "matrix/scalar.s",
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
    order = (list(range(len(modes))) + list(reversed(range(len(modes))))) * 3
    for path in paths:
        rows = check_output(
            [d / "probe", path],
            input="".join(f"{i} {g}\n" for g in (99, 0) for i in order),
            text=True,
        ).splitlines()
        print(rows[0])
        for i, m in enumerate(modes):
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
            print(m, median(wall), median(ticks), flush=True)


if __name__ == "__main__":
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    with TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        race(Path(tmp), sys.argv[1:])
