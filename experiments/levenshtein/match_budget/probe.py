"""Run a pinned, matched experiment. Only generated scratch files are edited."""

import os
import sys
from pathlib import Path
from statistics import median
from subprocess import check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[1]
REV = "07d3e60"


def pinned(name):
    return check_output(
        ["git", "show", f"{REV}:experiments/levenshtein/{name}"], cwd=ROOT, text=True
    )


def edit(s, old, new):
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, new)


def generate(d):
    driver = edit(
        pinned("bench.cpp"),
        "  bool clip = false;",
        "  bool clip = false;\n  unsigned mode=46;",
    )
    driver = edit(
        driver,
        '#include "band/interval.hpp"',
        pinned("band/interval.hpp") + "\n" + (HERE / "lcs.hpp").read_text(),
    )
    driver = edit(
        driver, '#include "symmetry/cyclic.hpp"', pinned("symmetry/cyclic.hpp")
    )
    # The checked baseline remains intact. Generate another instantiation
    # using the very same profiles for both the certificate and the trial.
    orig = pinned("packing/packing.hpp")
    w = edit(orig, "void packed9(", "void certified9(")
    w = edit(
        w,
        "  Band band(len,kernel.clip);",
        """  Band band(len,kernel.clip);
  band.radius = len*kernel.mode/100;
  auto scratch=make_unique_for_overwrite<Delta[]>(3*len);""",
    )
    w = edit(
        w,
        "    do {",
        """    do {
      int counts[3][4]{};""",
    )
    w = edit(
        w,
        "        auto text = w[at(4)].data();",
        """        auto text = w[at(4)].data();
        if(band.radius<len/2) {
          const char* texts[]={text,w[at(5)].data(),w[at(6)].data()};
          match_block<3,8>(texts,len,profile,p==0,last,scratch.get(),counts);
        }""",
    )
    w = edit(
        w,
        "    } while (band.retry(score,3));",
        """      bool certified=true;
      for(int t=0;t<3;t++)for(int k=0;k<4;k++)
        certified &= score[t][k]+counts[t][k]<=int(band.radius+1);
      if(certified) break;
    } while (band.retry(score,3));""",
    )
    # Unsafe no-retry control is used solely for the explicit counterexample.
    unchecked = edit(orig, "void packed9(", "void unchecked9(")
    unchecked = edit(unchecked, "} while (band.retry(score,3));", "} while (false);")
    driver = edit(driver, '#include "packing/packing.hpp"', orig + "\n" + w + "\n" + unchecked)
    driver = edit(
        driver,
        "packed9(w,i,kernel,out,carry.get());",
        """if(kernel.mode==46) packed9(w,i,kernel,out,carry.get());
        else certified9(w,i,kernel,out,carry.get());""",
    )
    (d / "trial.cpp").write_text(
        driver.split("int main(")[0] + "\n" + (HERE / "main.cpp").read_text()
    )
    (d / "intrinsics.hpp").write_text(pinned("intrinsics.hpp"))
    (d / "scalar.s").write_text(pinned("matrix/scalar.s"))


def run_probe(d, inputs):
    generate(d)
    run(["lake", "build", "FormLang.Experiments.MyersFused"], cwd=ROOT, check=True)
    run(["lake", "env", "lean", "--run", BASE / "Emit.lean", d], cwd=ROOT, check=True)
    run(
        [
            "g++",
            "-O3",
            "-mavx2",
            "-mpopcnt",
            "-std=c++20",
            "-Wl,-z,noexecstack",
            "trial.cpp",
            "scalar.s",
            "sys_row.o",
            "asm_row.o",
            "native.s",
            "sys_simd.s",
            "asm_simd.s",
            "-o",
            "match",
        ],
        cwd=d,
        check=True,
    )
    for path in inputs:
        data = check_output([d / "match", path], text=True).splitlines()
        groups = {}
        for line in data:
            mode, ms = line.split()
            groups.setdefault(mode, []).append(float(ms))
        for mode, values in groups.items():
            if len(values) != 8:
                raise ValueError("incomplete comparison")
            print(Path(path).name, mode, median(values), values, flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("pass the 72-word file")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        run_probe(Path(tmp), sys.argv[1:])
