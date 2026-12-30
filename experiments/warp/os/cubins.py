"""Offline resource check only. No CUDA context, launch, provider or billing."""

import re

from devices import cubin

# Translate the small OpenCL dialect used here, not arbitrary CUDA or Rust.
# `local` variables denote shared arrays; `local T *` are already pointers.
# The 16-byte vector accesses are to aligned compiler status records only.
PRELUDE = """
typedef unsigned long long ulong;
typedef unsigned int uint;
typedef unsigned short ushort;
typedef unsigned char uchar;
#define kernel extern "C" __global__
#define local
#define get_group_id(i) blockIdx.x
#define get_global_id(i) (blockIdx.x * blockDim.x + threadIdx.x)
#define get_local_id(i) threadIdx.x
#define get_local_size(i) blockDim.x
#define get_num_groups(i) gridDim.x
#define barrier(flags) __syncthreads()
#define mul_hi __umulhi
#define atomic_or atomicOr
#define vstore4(v,i,p) (((uint4*)(p))[i]=(v))
#define vload4(i,p) (((const uint4*)(p))[i])
static_assert(sizeof(ulong)==8 && sizeof(uint)==4 && sizeof(ushort)==2 && sizeof(uchar)==1,"word ABI");
"""


def source(machine, lab, slice_header):
    compiler = (lab / "compiler.cl").read_text()
    for name in ("front.h", "regs.h", "native.h", "slice.h"):
        marker = f'#include "{name}"'
        if compiler.count(marker) != 1:
            raise ValueError("unexpected compiler include")
        compiler = compiler.replace(
            marker, (slice_header if name == "slice.h" else lab / name).read_text()
        )
    src = machine + "\n" + compiler
    # Mark actual shared storage before dropping the OpenCL pointer qualifier.
    src, arrays = re.subn(
        r"(?m)^(\s*)local (?=union |uint (?:bad;|ir\[|status,))", r"\1__shared__ ", src
    )
    if arrays != 5 or re.search(r"(?m)^\s*local (?![^\n;]*\*)", src):
        raise ValueError("unrecognized workgroup storage")
    src = re.sub(r"\b(?:global|constant)\s+", "", src)
    src = src.replace("static inline ", "static __device__ __forceinline__ ")
    src = src.replace("static NOINLINE ", "static __device__ __noinline__ ")
    src = src.replace("(uint2)(", "make_uint2(").replace("(uint4)(", "make_uint4(")
    return (
        PRELUDE
        + src
        + '\nstatic_assert(sizeof(Request)==1036 && sizeof(VM)<=1024 && sizeof(Site)==16,"layout");\n'
    )


def check(machine, lab, header):
    src = source(machine, lab, header)
    for sm in (75, 86, 89, 120):
        code, log = cubin(src, sm)
        kernels = re.findall(r"Compiling entry function '([^']+)'", log)
        if sorted(kernels) != ["admit", "boot", "compile_batch", "retire"]:
            raise ValueError("missing device entry")
        print(f"sm_{sm}: {len(code)} bytes offline, no execution")
        for line in log.splitlines():
            if "Compiling entry function" in line or "Used " in line:
                print(line)
