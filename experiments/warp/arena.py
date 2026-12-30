"""Two execution paths, one pilot source. All measured GPU calls wait for completion."""

import ctypes
import os

import numpy as np
import pyopencl as cl
from cases import check_image


class Engines:
    def __init__(self, source, table, lib):
        self.cpu = ctypes.CDLL(str(lib))
        ptr = np.ctypeslib.ndpointer(flags=("C_CONTIGUOUS", "ALIGNED"))
        for name, args in [
            ("dispatch", [ptr, ctypes.c_uint]),
            ("counter8", [ptr]),
            ("pack", [ptr] * 3),
            ("restore", [ptr] * 2),
        ]:
            function = getattr(self.cpu, name)
            function.argtypes = [ctypes.c_uint, ptr, ptr, *args]
            function.restype = None
        self.threads = min(16, len(os.sched_getaffinity(0)))
        self.team(self.threads)
        self.device = next(
            (
                d
                for p in cl.get_platforms()
                for d in p.get_devices(cl.device_type.GPU)
                if d.available and d.compiler_available and d.endian_little
            ),
            None,
        )
        if self.device is None:
            raise RuntimeError(
                "no usable little-endian OpenCL GPU, refusing a CPU fallback"
            )
        self.ctx = cl.Context([self.device])
        self.q = cl.CommandQueue(
            self.ctx, properties=cl.command_queue_properties.PROFILING_ENABLE
        )
        program = cl.Program(self.ctx, source).build(options=["-cl-std=CL1.2"])
        self.kernels = {k.function_name: k for k in program.all_kernels()}
        self.table = table
        self.gpu_table = cl.Buffer(
            self.ctx, cl.mem_flags.READ_ONLY | cl.mem_flags.COPY_HOST_PTR, hostbuf=table
        )

    def team(self, threads):
        if self.cpu.team(threads) != threads:
            raise RuntimeError("OpenMP did not grant the requested CPU team")


class Arena:
    def __init__(self, engines, n, gpu):
        self.e, self.n, self.gpu = engines, n, gpu
        self.regs = self.alloc((4, n) if gpu else (n, 4), np.uint64)
        self.page = self.alloc((256, n) if gpu else (n, 256), np.uint8)
        self.directory = self.alloc((3, n), np.uint32)
        self.payload = self.alloc(256 * n, np.uint8)
        self.count = self.alloc(1, np.uint32)
        self.table = engines.gpu_table if gpu else engines.table

    def alloc(self, shape, dtype):
        if not self.gpu:
            return np.empty(shape, dtype)
        size = int(np.prod(shape)) * np.dtype(dtype).itemsize
        return cl.Buffer(self.e.ctx, cl.mem_flags.READ_WRITE, size)

    def write(self, dst, src):
        if self.gpu:
            cl.enqueue_copy(self.e.q, dst, src, is_blocking=True)
        else:
            np.copyto(dst, src)

    def read(self, src, dst):
        if self.gpu:
            cl.enqueue_copy(self.e.q, dst, src, is_blocking=True)
        else:
            np.copyto(dst, src[: len(dst)])

    def layout(self, data):
        return tuple(np.ascontiguousarray(a.T if self.gpu else a) for a in data)

    def load(self, physical):
        self.write(self.regs, physical[0])
        self.write(self.page, physical[1])

    def download(self, physical):
        self.read(self.regs, physical[0])
        self.read(self.page, physical[1])

    def state(self):
        out = [
            np.empty((w, self.n) if self.gpu else (self.n, w), dtype)
            for w, dtype in [(4, np.uint64), (256, np.uint8)]
        ]
        self.download(out)
        return tuple(a.T if self.gpu else a for a in out)

    def poison(self):
        for a in (self.regs, self.page):
            if self.gpu:
                cl.enqueue_fill_buffer(self.e.q, a, np.uint8(0xA5), 0, a.size).wait()
            else:
                a.view(np.uint8).fill(0xA5)

    def run(self, name, *args, turns=1):
        if not self.gpu:
            for _ in range(turns):
                getattr(self.e.cpu, name)(self.n, self.regs, self.page, *args)
            return []
        # In-order queue: a later turn must observe the preceding update.
        events = [
            self.e.kernels[name](
                self.e.q,
                (self.n,),
                None,
                np.uint32(self.n),
                self.regs,
                self.page,
                *args,
            )
            for _ in range(turns)
        ]
        events[-1].wait()
        return events

    def dispatch(self, quantum, turns=1):
        return self.run(
            "dispatch",
            self.table,
            np.uint32(quantum) if self.gpu else quantum,
            turns=turns,
        )

    def pack(self):
        if self.gpu:
            cl.enqueue_fill_buffer(self.e.q, self.count, np.uint32(0), 0, 4)
        return self.run("pack", self.directory, self.payload, self.count)

    def checkpoint(self, expected):
        # Rehome only the occupied prefix. Restore must work without the
        # original arena, worst-case packing capacity or unoccupied suffix.
        count = np.empty(1, np.uint32)
        self.read(self.count, count)
        blocks = int(count[0])
        if blocks > 16 * self.n:
            raise ValueError("payload exceeds reserved capacity")
        directory = np.empty((3, self.n), np.uint32)
        payload = np.empty(16 * blocks, np.uint8)
        self.read(self.directory, directory)
        if blocks:
            self.read(self.payload, payload)
        size = check_image(expected, directory, payload, blocks)
        # OpenCL forbids an empty allocation. The dummy byte is never read.
        self.compact = self.alloc(max(1, payload.size), np.uint8)
        if blocks:
            self.write(self.compact, payload)
        return size

    def restore(self):
        return self.run("restore", self.directory, self.compact)
