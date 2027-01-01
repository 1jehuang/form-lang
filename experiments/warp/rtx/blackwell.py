"""Only this driver and window.py travel with the cubin and synthetic inputs."""

import ctypes as ct
from contextlib import ExitStack
from time import monotonic_ns, process_time_ns, thread_time_ns

from cuda.bindings import driver as d

from window import LIMIT, METHODS, MODES, WINDOWS


def ok(call):
    status, *values = call
    if status != d.CUresult.CUDA_SUCCESS:
        raise RuntimeError(str(status))
    if len(values) == 1:
        return values[0]
    return values


def open_device(code):
    ok(d.cuInit(0))
    if ok(d.cuDeviceGetCount()) != 1:
        raise RuntimeError("exactly one device required")
    gpu = ok(d.cuDeviceGet(0))
    name = ok(d.cuDeviceGetName(128, gpu)).partition(b"\0")[0].decode().strip()

    def attr(key):
        return ok(
            d.cuDeviceGetAttribute(
                getattr(d.CUdevice_attribute, "CU_DEVICE_ATTRIBUTE_" + key), gpu
            )
        )

    sm = attr("COMPUTE_CAPABILITY_MAJOR") * 10 + attr("COMPUTE_CAPABILITY_MINOR")
    if "RTX PRO 6000" not in name.upper() or sm != 120 or attr("WARP_SIZE") != 32:
        raise RuntimeError(f"wrong hardware: {name} sm_{sm}")
    ok(d.cuCtxSetCurrent(ok(d.cuDevicePrimaryCtxRetain(gpu))))
    device = {
        "name": name,
        "sm": sm,
        "sms": attr("MULTIPROCESSOR_COUNT"),
        "memory": ok(d.cuDeviceTotalMem(gpu)),
        "driver": ok(d.cuDriverGetVersion()),
    }
    module = ok(d.cuModuleLoadData(code))
    kernels = {
        n: ok(d.cuModuleGetFunction(module, n.encode()))
        for n in ("produce", "fanout", "retire", "compare_all")
    }
    return device, kernels


class Queue:
    def __init__(self, kernels, stack):
        self.kernels = kernels
        self.stack = stack
        self.q = ok(d.cuStreamCreate(1))
        stack.callback(ok_free, d.cuStreamDestroy, self.q)
        self.start = self.event()
        self.end = self.event()

    def event(self):
        event = ok(d.cuEventCreate(int(d.CUevent_flags.CU_EVENT_BLOCKING_SYNC)))
        self.stack.callback(ok_free, d.cuEventDestroy, event)
        return event

    def alloc(self, size, pinned=False):
        ptr = ok(d.cuMemAllocHost(size) if pinned else d.cuMemAlloc(size))
        self.stack.callback(ok_free, d.cuMemFreeHost if pinned else d.cuMemFree, ptr)
        return int(ptr)

    def launch(self, name, blocks, buffers, values):
        args = [ct.c_uint64(x) for x in buffers] + [ct.c_uint32(x) for x in values]
        argv = (ct.c_void_p * len(args))(*(ct.addressof(p) for p in args))
        ok(
            d.cuLaunchKernel(
                self.kernels[name],
                blocks,
                1,
                1,
                64,
                1,
                1,
                0,
                self.q,
                ct.addressof(argv),
                0,
            )
        )

    def fence(self):
        ok(d.cuEventRecord(self.end, self.q))
        ok(d.cuEventSynchronize(self.end))

    def measure(self, executable):
        # The entire hot path. No per-slot submission, poll loop or callback.
        process, thread = process_time_ns(), thread_time_ns()
        start = monotonic_ns()
        ok(d.cuEventRecord(self.start, self.q))
        ok(d.cuGraphLaunch(executable, self.q))
        self.fence()
        wall = monotonic_ns() - start
        cpu = thread_time_ns() - thread
        total = process_time_ns() - process
        device = round(1e6 * ok(d.cuEventElapsedTime(self.start, self.end)))
        return {
            "wall_ns": wall,
            "device_ns": device,
            "thread_ns": cpu,
            "process_ns": total,
        }


def ok_free(func, arg):
    ok(func(arg))


class Session:
    def __init__(self, queue, w, data):
        if len(data) != w.inbox:
            raise ValueError("invalid input length")
        self.w = w
        self.queue = queue
        self.inbox = queue.alloc(w.inbox)
        self.out = queue.alloc(w.output)
        self.plans = queue.alloc(1028 * w.slots)
        self.status = queue.alloc(4 * w.geometry("tile1k")[2])
        self.src = queue.alloc(w.inbox, pinned=True)
        self.dst = queue.alloc(w.output, pinned=True)
        self.gold = queue.alloc(w.output)
        self.fail = queue.alloc(4)
        ct.memmove(self.src, data, len(data))
        ok(d.cuMemcpyHtoDAsync(self.inbox, self.src, w.inbox, queue.q))
        ok(d.cuMemsetD32Async(self.fail, LIMIT, 1, queue.q))
        queue.fence()

    def capture(self, method, transfer):
        w, queue = self.w, self.queue
        q = queue.q
        policy, chunk, groups = w.geometry(method)
        dims = (w.tenants, w.posts, w.width, chunk)
        mail = self.inbox + 16 * w.tenants
        ok(
            d.cuStreamBeginCapture(
                q, d.CUstreamCaptureMode.CU_STREAM_CAPTURE_MODE_THREAD_LOCAL
            )
        )
        if transfer:
            ok(d.cuMemcpyHtoDAsync(self.inbox, self.src, w.inbox, q))
        ok(d.cuMemsetD32Async(self.out, 0xA5A5A5A5, w.output // 4, q))
        if w.stress:
            # Damage the two outside guards, never the payload. First turn only.
            ok(d.cuMemsetD32Async(self.out + w.header, 0, 1, q))
            ok(d.cuMemsetD32Async(self.out + w.outbox - 4, 0, 1, q))
        state = self.inbox
        for turn in range(w.turns):
            out = self.out + w.outbox * turn
            if policy:
                ok(d.cuMemsetD32Async(self.status, 0xA5A5A5A5, groups, q))
            queue.launch(
                "produce",
                groups if policy == 1 else w.slots,
                (state, mail, out, self.plans, self.status),
                (*dims, policy),
            )
            if policy == 2:
                queue.launch("fanout", groups, (self.plans, out, self.status), dims)
            if policy:
                queue.launch("retire", w.slots, (state, out, self.status), dims)
            state = out  # replay against the actual on-device successor page
        if transfer:
            ok(d.cuMemcpyDtoHAsync(self.dst, self.out, w.output, q))
        graph = ok(d.cuStreamEndCapture(q))
        executable = ok(d.cuGraphInstantiate(graph, 0))
        ok(d.cuGraphDestroy(graph))
        queue.stack.callback(ok_free, d.cuGraphExecDestroy, executable)
        return executable

    def compare(self, first, transfer):
        # Outside both clocks. Check delivered bytes on transfer runs, not just
        # the source of the DMA. Every comparison accumulates into a sticky word.
        q, count = self.queue.q, self.w.output // 4
        if first:
            ok(d.cuMemcpyDtoDAsync(self.gold, self.out, self.w.output, q))
        if transfer:
            ok(d.cuMemcpyHtoDAsync(self.out, self.dst, self.w.output, q))
        self.queue.launch(
            "compare_all",
            (count + 63) // 64,
            (self.gold, self.out, self.fail),
            (count,),
        )
        self.queue.fence()

    def finish(self):
        q, count = self.queue.q, self.w.output // 4
        failure = ct.c_uint32(0)
        ok(d.cuMemcpyDtoH(ct.addressof(failure), self.fail, 4))
        if failure.value != LIMIT:
            raise ValueError(
                f"{self.w.name}: GPU image mismatch at word {failure.value}"
            )
        # Destructive negative control on the disposable candidate only.
        ok(d.cuMemsetD32Async(self.out + self.w.output - 4, 0, 1, q))
        self.compare(False, False)
        ok(d.cuMemcpyDtoH(ct.addressof(failure), self.fail, 4))
        if failure.value != count - 1:
            raise ValueError("last-word comparison control failed")
        ok(d.cuMemcpyDtoHAsync(self.dst, self.gold, self.w.output, q))
        self.queue.fence()
        return ct.string_at(self.dst, self.w.output)


def run(code, inputs):
    device, kernels = open_device(code)
    results = []
    for w, raw in zip(WINDOWS, inputs, strict=True):
        with ExitStack() as release:
            queue = Queue(kernels, release)
            s = Session(queue, w, raw)
            graphs = {
                (mode, m): s.capture(m, mode == "transfer")
                for mode in MODES
                for m in METHODS
            }
            samples = []
            for r, mode, method in w.order():
                if mode == "transfer":
                    # Ensure a missing upload cannot pass by retaining the last inbox.
                    ok(d.cuMemsetD32Async(s.inbox, 0, w.inbox // 4, queue.q))
                    queue.fence()
                times = queue.measure(graphs[mode, method])
                s.compare(not samples, mode == "transfer")
                samples.append(dict(trial=r, mode=mode, method=method, **times))
            results.append((samples, s.finish()))
    return device, results
