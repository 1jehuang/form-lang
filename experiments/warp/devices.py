"""Small in-order adapters. Prepare arguments before timing and wait once per batch."""

import ctypes as ct
import os
import subprocess as sp
import weakref
from importlib.metadata import distribution
from pathlib import Path
from time import perf_counter_ns

import numpy as np

HERE = Path(__file__).resolve().parent
ABI = {
    "mailbox": "iipppp",
    "mailbox_grid": "iippp",
    "mailbox_simd": "iipp",
    "reset_bins": "p",
    "classify": "ippp",
    "reorder": "ippp",
    "native": "ipppi",
    "sweep": "iipppppii",
    "serve": "iipppppiipi",
    "freeze": "ipppppppi",
    "thaw": "iipppppppp",
    "thaw_run": "iippppppppp",
    "interleaved": "ippp",
    "encode": "ipppi",
    "decode": "iippppppi",
}


def compiler_source(body):
    src = "\n".join(
        (HERE / name).read_text() for name in ("resident.h", "schedule.h", "mail.h")
    )
    if src.count("/* FORM_ROWS */") != 1:
        raise ValueError("missing Form insertion point")
    return src.replace("/* FORM_ROWS */", body)


class CPU:
    name = "cpu"

    def __init__(self, src, work, threads):
        lib = work / "warp.so"
        sp.run(
            [
                "gcc",
                "-O3",
                "-march=native",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-std=c11",
                "-shared",
                "-fPIC",
                "-fopenmp",
                "-x",
                "c",
                "-",
                "-llz4",
                "-lzstd",
                "-o",
                lib,
            ],
            check=True,
            input=(src + (HERE / "conventional.c").read_text()).encode(),
        )
        self.lib = ct.CDLL(str(lib))
        for name, spec in ABI.items():
            fn = getattr(self.lib, name)
            fn.argtypes = [ct.c_uint if c == "i" else ct.c_void_p for c in spec]
            fn.restype = ct.c_uint if name in ("encode", "decode") else None
        self.threads = threads
        self.team(threads)
        cpu = next(
            (
                l.split(":")[1].strip()
                for l in Path("/proc/cpuinfo").read_text().splitlines()
                if l.startswith("model name")
            ),
            "unknown",
        )
        self.info = {
            "processor": cpu,
            "threads": threads,
            "affinity": len(os.sched_getaffinity(0)),
            "gcc": sp.check_output(["gcc", "-dumpfullversion"], text=True).strip(),
            "lz4": self.lib.LZ4_versionNumber(),
            "zstd": self.lib.ZSTD_versionNumber(),
        }

    def team(self, n):
        self.workers = self.lib.team(n)
        if self.workers != n:
            raise RuntimeError("wrong OpenMP team size")

    def alloc(self, size):
        return np.empty(max(1, size), np.uint8)

    def write(self, dst, src):
        dst[:] = src.view(np.uint8).reshape(-1)

    def read(self, src, dst):
        dst.view(np.uint8).reshape(-1)[:] = src[: dst.nbytes]

    def copy(self, dst, src, size):
        dst[:size] = src[:size]

    def prepare(self, name, width, args, clear=None):
        fn = getattr(self.lib, name)
        argv = tuple(
            a.ctypes.data if c == "p" else int(a)
            for c, a in zip(ABI[name], args, strict=True)
        )

        def call():
            if clear is not None:
                clear[:4] = 0
            return fn(*argv)

        # Hold buffers until all calls retire, even after a scratch arena swap.
        call.buffers = args
        return call

    def run(self, batch):
        start = perf_counter_ns()
        for call in batch:
            self.result = call()
        return perf_counter_ns() - start, None


class OpenCL:
    name = "opencl"

    def __init__(self, src):
        import pyopencl as cl

        self.cl = cl
        dev = next(
            (
                d
                for p in cl.get_platforms()
                for d in p.get_devices(cl.device_type.GPU)
                if d.available and d.compiler_available and d.endian_little
            ),
            None,
        )
        if not dev:
            raise RuntimeError("no little-endian OpenCL GPU, refusing CPU fallback")
        self.ctx = cl.Context([dev])
        self.q = cl.CommandQueue(
            self.ctx, properties=cl.command_queue_properties.PROFILING_ENABLE
        )
        program = cl.Program(self.ctx, src).build(options=["-cl-std=CL1.2"])
        self.kernels = {k.function_name: k for k in program.all_kernels()}
        self.units = dev.max_compute_units
        self.info = {
            "processor": dev.name,
            "driver": dev.driver_version,
            "units": self.units,
            "memory": dev.global_mem_size,
            "opencl": dev.version,
        }

    def alloc(self, size):
        return self.cl.Buffer(self.ctx, self.cl.mem_flags.READ_WRITE, max(1, size))

    def write(self, dst, src):
        self.cl.enqueue_copy(self.q, dst, src, is_blocking=True)

    def read(self, src, dst):
        self.cl.enqueue_copy(self.q, dst, src, is_blocking=True)

    def copy(self, dst, src, size):
        if size:
            self.cl.enqueue_copy(self.q, dst, src, byte_count=size).wait()

    def prepare(self, name, width, args, clear=None):
        fn, block = self.kernels[name], 32 if name in ("serve", "mailbox") else 128
        grid = ((width + block - 1) // block * block,)
        argv = tuple(
            np.uint32(a) if c == "i" else a
            for c, a in zip(ABI[name], args, strict=True)
        )

        def call():
            if clear is not None:
                self.cl.enqueue_fill_buffer(self.q, clear, np.uint32(0), 0, 4)
            return fn(self.q, grid, (block,), *argv)

        return call

    def run(self, batch):
        start = perf_counter_ns()
        first, *rest = [call() for call in batch]
        last = rest[-1] if rest else first
        last.wait()
        elapsed = perf_counter_ns() - start
        return elapsed, last.profile.end - first.profile.start


def check(status):
    if status[0]:
        raise RuntimeError(str(status[0]))
    if len(status) == 2:
        return status[1]
    return status[1:]


def cubin(src, sm):
    # No GPU or CUDA driver required to generate real machine code offline.
    pkg = distribution("nvidia-cuda-nvrtc-cu12")
    ct.CDLL(
        str(pkg.locate_file("nvidia/cuda_nvrtc/lib/libnvrtc.so.12")),
        mode=ct.RTLD_GLOBAL,
    )
    from cuda.bindings import nvrtc as r

    program = check(r.nvrtcCreateProgram(src.encode(), b"warp.cu", 0, [], []))
    try:
        opts = [
            b"--std=c++17",
            f"--gpu-architecture=sm_{sm}".encode(),
            b"--ptxas-options=-v",
        ]
        status = r.nvrtcCompileProgram(program, len(opts), opts)
        log = b" " * check(r.nvrtcGetProgramLogSize(program))
        check(r.nvrtcGetProgramLog(program, log))
        if status[0]:
            raise RuntimeError(log.decode())
        code = b" " * check(r.nvrtcGetCUBINSize(program))
        check(r.nvrtcGetCUBIN(program, code))
        if not code.startswith(b"\x7fELF"):
            raise ValueError("NVRTC did not emit a cubin")
        return code, log.decode().rstrip("\0")
    finally:
        check(r.nvrtcDestroyProgram(program))


class Allocation:
    def __init__(self, driver, size):
        self.ptr = check(driver.cuMemAlloc(max(1, size)))
        self.size = size
        weakref.finalize(self, driver.cuMemFree, self.ptr)


class CUDA:
    name = "cuda"

    def __init__(self, src):
        from cuda.bindings import driver as d

        self.d = d
        check(d.cuInit(0))
        dev = check(d.cuDeviceGet(0))
        ctx = check(d.cuDevicePrimaryCtxRetain(dev))
        check(d.cuCtxSetCurrent(ctx))

        def attr(name):
            key = getattr(d.CUdevice_attribute, "CU_DEVICE_ATTRIBUTE_" + name)
            return check(d.cuDeviceGetAttribute(key, dev))

        self.units = attr("MULTIPROCESSOR_COUNT")
        sm = attr("COMPUTE_CAPABILITY_MAJOR") * 10 + attr("COMPUTE_CAPABILITY_MINOR")
        # The binding can return a NUL-terminated name followed by both
        # zeroes and spaces. Decode only the C string, not the whole buffer.
        name = check(d.cuDeviceGetName(128, dev)).partition(b"\0")[0].decode()
        self.info = {
            "processor": name.rstrip(),
            "driver": check(d.cuDriverGetVersion()),
            "sm": sm,
            "units": self.units,
            "memory": check(d.cuDeviceTotalMem(dev)),
            "watchdog": attr("KERNEL_EXEC_TIMEOUT"),
        }
        code, self.info["ptxas"] = cubin(src, sm)
        self.module = check(d.cuModuleLoadData(code))
        self.kernels = {
            name: check(d.cuModuleGetFunction(self.module, name.encode()))
            for name in (
                "serve",
                "mailbox",
                "mailbox_grid",
                "sweep",
                "freeze",
                "thaw",
                "thaw_run",
                "reset_bins",
                "classify",
                "reorder",
            )
        }
        self.q = check(d.cuStreamCreate(0))
        self.start = check(d.cuEventCreate(0))
        self.end = check(d.cuEventCreate(0))

    def alloc(self, size):
        return Allocation(self.d, size)

    def write(self, dst, src):
        if src.nbytes != dst.size:
            raise ValueError("wrong upload size")
        check(self.d.cuMemcpyHtoD(dst.ptr, src.ctypes.data, src.nbytes))

    def read(self, src, dst):
        if dst.nbytes > src.size:
            raise ValueError("wrong download size")
        check(self.d.cuMemcpyDtoH(dst.ctypes.data, src.ptr, dst.nbytes))

    def copy(self, dst, src, size):
        if size:
            if size > min(dst.size, src.size):
                raise ValueError("wrong copy size")
            check(self.d.cuMemcpyDtoD(dst.ptr, src.ptr, size))
            check(self.d.cuCtxSynchronize())

    def prepare(self, name, width, args, clear=None):
        fn, block = self.kernels[name], 128
        if name in ("serve", "mailbox") and width % block:
            raise ValueError("four whole worker warps per block required")
        blocks = (width + block - 1) // block
        params = [
            ct.c_uint(a) if c == "i" else ct.c_uint64(int(a.ptr))
            for c, a in zip(ABI[name], args, strict=True)
        ]
        argv = (ct.c_void_p * len(params))(*(ct.addressof(p) for p in params))

        def call():
            if clear is not None:
                check(self.d.cuMemsetD32Async(clear.ptr, 0, 1, self.q))
            check(
                self.d.cuLaunchKernel(
                    fn, blocks, 1, 1, block, 1, 1, 0, self.q, ct.addressof(argv), 0
                )
            )

        call.buffers = (params, args)
        return call

    def run(self, batch):
        start = perf_counter_ns()
        check(self.d.cuEventRecord(self.start, self.q))
        for call in batch:
            call()
        check(self.d.cuEventRecord(self.end, self.q))
        check(self.d.cuEventSynchronize(self.end))
        elapsed = perf_counter_ns() - start
        return elapsed, round(
            1e6 * check(self.d.cuEventElapsedTime(self.start, self.end))
        )
