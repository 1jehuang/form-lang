"""Compare directional cuts for non-ring batches against the adaptive control."""

from pathlib import Path
import os
from statistics import median
from subprocess import run, check_output, DEVNULL
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]


def driver():
    src = check_output(
        ["git", "show", "07d3e60:experiments/levenshtein/bench.cpp"],
        cwd=ROOT,
        text=True,
    )
    src = src.replace("  bool clip = false;", "  bool clip = false; unsigned cut = 0;")
    a = src.index("        if (quad) {\n          kernel.quad[index]")
    b = src.index("        for (size_t t = 0; t < streams;", a)
    calls = (
        src[a:b]
        .replace("text,end,", "text+lo,text+hi,")
        .replace("text, end,", "text+lo, text+hi,")
        .replace("carry.get()", "incoming")
    )
    for n in (1, 2, 3):
        calls = calls.replace(f"w[j+{n}].data()", f"w[j+{n}].data()+lo")
    src = (
        src[:a]
        + """        size_t lo=0, hi=w[j].size();
        Delta* incoming=carry.get();
        if (applyCut) {
          size_t p=b*64;
          lo=p>left ? p-left : 0;
          size_t prev=min(hi,p+right);
          hi=min(hi,p+64+right);
          if (b && prev<hi) memset(incoming+streams*prev,0,(hi-prev)*streams*sizeof(Delta));
          incoming+=lo*streams;
        }
"""
        + calls
        + src[b:]
    )
    src = src.replace(
        "      for (auto& v : score) v.fill(w[j].size());",
        """
      const size_t len=w[j].size(), longest=w[i+width-1].size(), shortest=w[i].size();
      bool applyCut=!cpp && kernel.cut && j>=i+width && blocks>=3 && len>=2*longest;
      const size_t left=longest*kernel.cut/100;
      const size_t right=len-shortest+shortest*kernel.cut/100;
      const bool fused=!cpp && streams==1 && blocks>=2 && blocks<=5 && kernel.fused[blocks-2];
      if (fused) applyCut=false;
      for (;;) {
      for (auto& v : score) v.fill(len);""",
    )
    src = src.replace(
        "      for (size_t t = 0; t < streams; ++t)\n        for (size_t k = 0; k < min(width, j+t-i);",
        """      if (!applyCut || kernel.cut==50) break;
      bool ok=true;
      for(size_t k=0;k<width;k++) {
        size_t gap=len-w[i+k].size();
        size_t ceiling=gap+2*min(left,right-gap)+1;
        for(size_t t=0;t<streams;t++) ok &= size_t(score[t][k])<=ceiling;
      }
      if(ok) break;
      applyCut=false;
      }
      for (size_t t = 0; t < streams; ++t)
        for (size_t k = 0; k < min(width, j+t-i);""",
    )
    assert src.count("size_t ceiling=") == 1
    return src


def holdout(d, paths):
    base = check_output(
        ["git", "show", "07d3e60:experiments/levenshtein/bench.cpp"],
        cwd=ROOT,
        text=True,
    )
    base = base.split("int main(")[0]
    candidate = driver()
    start = candidate.index("template<bool cpp, bool plan = true, bool narrow")
    stop = candidate.index("template<bool cpp, bool plan = true, const Kernel&")
    for mode in ("35", "50"):
        if mode == "50":
            candidate = (HERE / "bench.cpp").read_text()
            start = candidate.index("template<bool cpp, bool plan = true, bool narrow")
            stop = candidate.index("template<bool cpp, bool plan = true, const Kernel&")
        specialization = (
            candidate[start:stop]
            .replace("kernel.cut", mode)
            .replace("drive", "drive" + mode)
            .replace("hybrid", "hybrid" + mode)
        )
        base += specialization
    (d / "hold.cpp").write_text(base + (HERE / "skew/holdout.cpp").read_text())
    run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-mavx2",
            "-mpopcnt",
            "-DCOUNTER_SEARCH",
            "-I",
            HERE,
            "-Wl,-z,noexecstack",
            "hold.cpp",
            HERE / "matrix/scalar.s",
            "sys_row.o",
            "asm_row.o",
            "native.s",
            "sys_simd.s",
            "asm_simd.s",
            "-o",
            "hold",
        ],
        cwd=d,
        check=True,
    )
    for path in paths:
        rows = check_output([d / "hold", path], text=True).splitlines()
        print(
            path,
            [
                median(
                    float(r.split()[1].split("=")[1]) for r in rows if int(r[0]) == i
                )
                for i in range(3)
            ],
            flush=True,
        )


def race(d, paths):
    run(
        ["lake", "build", "FormLang.Experiments.MyersFused"],
        cwd=ROOT,
        check=True,
        stdout=DEVNULL,
    )
    run(["lake", "env", "lean", "--run", HERE / "Emit.lean", d], cwd=ROOT, check=True)
    # The earlier Kernel lacks the later profile/frontier switches. Keep
    # its equal-length headers with the matching pinned driver.
    for path in ["band/interval.hpp", "packing/packing.hpp", "symmetry/cyclic.hpp"]:
        (d / path).parent.mkdir(exist_ok=True)
        (d / path).write_bytes(check_output(["git", "show", "07d3e60:experiments/levenshtein/" + path], cwd=ROOT))
    if os.getenv("HOLDOUT"):
        # Disjoint alphabets deliberately defeat the narrow trial.
        reject = d / "disjoint.txt"
        reject.write_text("\n".join(["ab" * 120] * 4 + ["cd" * 375] * 9))
        return holdout(d, paths + [reject])
    modes = [0, 50, 40, 35, 30, 25, 20]
    (d / "driver.cpp").write_text(driver())
    (d / "variants.hpp").write_text(
        "const Kernel variants[] = {"
        + ",".join(f"[]{{auto k=nativeCode;k.cut={m};return k;}}()" for m in modes)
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
