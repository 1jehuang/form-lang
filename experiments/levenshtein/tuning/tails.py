"""Compare tail scheduling and carry initialization on the pre-window driver."""

import sys
from pathlib import Path
from statistics import median
from subprocess import check_output, run

here = Path(__file__).resolve().parents[1]
d = Path(sys.argv[1]).resolve()
(d / "symmetry").mkdir(exist_ok=True)
(d / "symmetry/cyclic.hpp").write_bytes(check_output(["git", "show", "04a5b08:experiments/levenshtein/symmetry/cyclic.hpp"]))
s = check_output(
    ["git", "show", "04a5b08:experiments/levenshtein/bench.cpp"], text=True
)
s = "#include <memory>\n" + s.replace(
    "int limit, bool subseq>", "int limit, bool subseq, int policy=0>"
).replace("Ring ring = Ring::off>", "Ring ring = Ring::off, int policy=0>").replace(
    "Ring ring=Ring::automatic>", "Ring ring=Ring::automatic, int policy=0>"
).replace("true,limit,subseq,ring>", "true,limit,subseq,ring,policy>").replace(
    "limit,subseq>(w,i", "limit,subseq,policy>(w,i"
)
s = s.replace(
    "  vector<Delta> carry(limit*w.back().size());",
    """  auto carry = (policy&4) ? make_unique_for_overwrite<Delta[]>(limit*w.back().size()) : make_unique<Delta[]>(limit*w.back().size());""",
).replace("carry.data()", "carry.get()")
s = s.replace(
    "w[j].size() == w[j+3].size();",
    """w[j].size() == w[j+3].size();
    if constexpr (policy&3) {
      auto exact = [&](size_t n){return j+n<=w.size() && w[j].size()==w[j+n-1].size() && (j+n==w.size() || w[j].size()!=w[j+n].size());};
      if (quad && ((policy%4==1 && (exact(9)||exact(6))) || (policy%4==2 && exact(5)) || (policy%4==3 && exact(6)))) quad=false;
    }""",
)
a = s.index("  if (fusion) {")
b = s.index("  if (quads)", a)
s = (
    s[:a]
    + """  if(fusion){
    auto run = [&](int policy) {
      switch(policy){
"""
    + "".join(
        f'case {n}: bench("p{n}",[](const Words& x){{return hybrid<false,true,4,Ring::automatic,{n}>(x,nativeCode);}},31);break;\n'
        for n in range(8)
    )
    + """      }
    };
    mt19937 rng(934);array<int,8> ids{0,1,2,3,4,5,6,7};
    for(int i=0;i<8;i++){shuffle(ids.begin(),ids.end(),rng);for(int k:ids)run(k);}
    return 0;
  }
"""
    + s[b:]
)
(d / "probe.cpp").write_text(s)
run(
    [
        "g++",
        "-O3",
        "-std=c++20",
        "-mavx2",
        "-mpopcnt",
        "-I",
        here,
        "probe.cpp",
        here / "matrix/scalar.s",
        "asm_row.o",
        "sys_row.o",
        "native.s",
        "sys_simd.s",
        "asm_simd.s",
        "-Wl,-z,noexecstack",
        "-o",
        "probe",
    ],
    cwd=d,
    check=True,
)
for path in sys.argv[2:]:
    line(d / "symmetry").mkdir(exist_ok=True)
(d / "symmetry/cyclic.hpp").write_bytes(check_output(["git", "show", "04a5b08:experiments/levenshtein/symmetry/cyclic.hpp"]))
s = check_output([d / "probe", path, "--fusion"], text=True).splitlines()
    print(path, lines[0], flush=True)
    for n in range(8):
        values = [float(line.split()[2]) for line in lines if line.startswith(f"p{n} ")]
        print(n, median(values), flush=True)
