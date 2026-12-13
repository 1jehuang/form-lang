"""Build and compare planning policies in an isolated, pinned driver."""

import sys
from pathlib import Path
from statistics import median
from subprocess import check_output, run

HERE = Path(__file__).resolve().parent


def edit(src, old, new):
    if src.count(old) != 1:
        raise ValueError(old)
    return src.replace(old, new)


def prepare(d):
    src = d / "experiments/levenshtein"
    s = (src / "bench.cpp").read_text().split("int main(")[0]
    s = edit(s, "  bool clip = false;", "  bool clip = false;\n  int policy = 0;")
    s = edit(
        s,
        "vector<unsigned char> batch_widths(const Words& w, bool narrow)",
        "vector<unsigned char> batch_widths(const Words& w, bool narrow, int policy)",
    )
    s = edit(
        s,
        "size_t steps = bytes * ((w[i+n-1].size()+63)/64) + cost[i+n];",
        """size_t depth=(w[i+n-1].size()+63)/64;
      size_t steps=bytes*(325*depth + (policy==1?178:0)*(depth-1))+cost[i+n];""",
    )
    s = edit(s, "batch_widths(w,narrow)", "batch_widths(w,narrow,kernel.policy)")
    # Reverse every full quad of the equal-length suffix against medium patterns.
    s = edit(
        s,
        "  auto widths = plan ?",
        """  const size_t split = w.size() - (upper_bound(w.rbegin(), w.rend(), w.back().size(),
      [](size_t len,const string& s){return len>s.size();}) - w.rbegin());
  const size_t revEnd=split+4*((w.size()-split)/4);
  size_t revStart=split;
  auto widths = plan ?""",
    )
    s = edit(
        s,
        "    if (width > 4) {",
        """    const bool reverse=kernel.policy==2 && i+width<=split && w[i].size()>64;
    if(reverse)revStart=min(revStart,i);
    if (width > 4) {""",
    )
    s = edit(
        s,
        "    for (size_t j = i+1; j < w.size(); ++j) {\n      auto text",
        """    for (size_t j = i+1; j < w.size(); ++j) {
      if(reverse && j>=split && j<revEnd)continue;
      auto text""",
    )
    s = edit(
        s,
        "  return out;\n}\n\n// For a^n",
        """  if(revStart<split) for(size_t p=split;p<revEnd;p+=4){
    const auto len=w.back().size(), depth=(len+63)/64;
    vector<Profile> eq(depth);
    for(size_t k=0;k<4;k++)for(size_t b=0;b<len;b++)eq[b/64][(unsigned char)w[p+k][b]][k]|=Word(1)<<(b%64);
    for(size_t i=revStart;i<split;i++){
      int score[4]{};
      for(size_t b=0;b<depth;b++){
        Delta d;
        int index=b==0?(depth==1?0:1):(b+1==depth?3:2);
        kernel.single[index](w[i].data(),w[i].data()+w[i].size(),&eq[b],carry.get(),&d);
        auto mask=~Word(0)>>(b+1==depth?64*depth-len:0);
        for(int k=0;k<4;k++)score[k]+=popcount(d.pos[k]&mask)-popcount(d.neg[k]&mask);
      }
      for(int k=0;k<4;k++)out[base(p+k)+i]=int(w[i].size())+score[k];
    }
  }
  return out;
}

// For a^n""",
    )
    a = s.index("// Pack independent")
    b = s.index('#include "band/interval.hpp"')
    body = s[a:b].replace("w.size()", "stop")
    body = edit(
        body,
        "  for (size_t j = i+1; j < stop;)",
        """  size_t stop=w.size();
  if(kernel.policy>=3 && (sizeof(T)==2 || kernel.policy>=5))
    stop=certify<T>(w,i,width,profile,mask,out,stop,kernel.policy%2 == 1);
  for (size_t j = i+1; j < stop;)""",
    )
    s = s[:a] + '#include "certificate.hpp"\n' + body + s[b:]
    (d / "trial.hpp").write_text(s)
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
            d,
            "-I",
            src,
            "-I",
            HERE,
            HERE / "trial.cpp",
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


if __name__ == "__main__":
    d = Path(sys.argv[1]).resolve()
    prepare(d)
    for path in sys.argv[2:]:
        rows = check_output([d / "trial", path], text=True).splitlines()
        print(path, rows[0])
        print("policy  time_us  cycles")
        for k in range(7):
            group = [r.split() for r in rows[1:] if r.startswith(str(k) + " ")]
            print(
                k,
                median(float(r[1]) for r in group),
                median(float(r[2].split("=")[1]) for r in group),
                flush=True,
            )
