import os
import sys
from pathlib import Path
from statistics import median
from subprocess import check_output, run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
if len(sys.argv) < 2:
    sys.exit("expected input paths")

scratch = TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR"))
d = Path(scratch.name)
root = here.parents[2]
# This experiment uses the pre-stagger driver. The current emitter appends
# new symbols, but the old table only links the original single-block loops.
archive = check_output(
    ["git", "archive", "de7d647", "experiments/levenshtein"], cwd=root
)
run(["tar", "xf", "-", "-C", d], input=archive, check=True)
os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
run(["lake", "build", "FormLang.Experiments.MyersFused"], cwd=root, check=True)
run(
    ["lake", "env", "lean", "--run", here.parent / "Emit.lean", d], cwd=root, check=True
)
src = d / "experiments/levenshtein"
s = (src / "bench.cpp").read_text().split("int main(")[0]
s = s.replace("  bool frontier = false;", "  bool frontier = false; int policy=0;")
s = s.replace(
    '#include "weighted/certificate.hpp"',
    '#include "weighted/certificate.hpp"\n#include "scan.hpp"',
)
s = s.replace(
    "  for (size_t j = i+1; j < stop;)",
    """  if constexpr(sizeof(T)==4) {
    switch(kernel.policy){
    case 1:stop=skip32<1,4>(w,i,width,profile,mask,out);break;
    case 2:stop=skip32<1,3>(w,i,width,profile,mask,out);break;
    case 3:stop=skip32<1,2>(w,i,width,profile,mask,out);break;
    case 4:stop=skip32<2,1>(w,i,width,profile,mask,out);break;
    }
  }
  for (size_t j = i+1; j < stop;)""",
)
(d / "trial.hpp").write_text(s)
t = (
    (src / "weighted/trial.cpp")
    .read_text()
    .replace("0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0", "0,1,2,3,4,4,3,2,1,0")
)
(d / "trial.cpp").write_text(t)
run(
    [
        "g++",
        "-std=c++20",
        "-O3",
        "-mavx2",
        "-mpopcnt",
        "-Wall",
        "-Wextra",
        "-I",
        here,
        "-I",
        src,
        "trial.cpp",
        src / "matrix/scalar.s",
        "asm_row.o",
        "sys_row.o",
        "native.s",
        "asm_simd.s",
        "sys_simd.s",
        "-Wl,-z,noexecstack",
        "-o",
        "trial",
    ],
    cwd=d,
    check=True,
)
for path in sys.argv[1:]:
    rows = check_output([d / "trial", path], text=True).splitlines()
    for k in range(5):
        g = [r.split() for r in rows[1:] if r.startswith(str(k) + " ")]
        print(
            Path(path).name,
            k,
            median(float(r[1]) for r in g),
            median(float(r[2].split("=")[1]) for r in g),
            flush=True,
        )
