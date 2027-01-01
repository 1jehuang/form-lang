"""One graph versus 16 submissions. Identical checked GPU work, one wait either way."""

import ctypes as ct
from contextlib import ExitStack
from time import monotonic_ns, process_time_ns, thread_time_ns

from window import LIMIT, RECORD, Window

TURN = Window("chain", 1024, 1, 1024)
STEPS = 16
SOURCE = 16 * TURN.tenants + RECORD * TURN.slots * STEPS
IMAGE = TURN.outbox * STEPS
REPLAYS = 512
ORDER = ("joined", "separate", "separate", "joined") * 4


def run(code, packets):
    from blackwell import Queue, d, ok, ok_free, open_device

    (data,) = packets
    if len(data) != SOURCE or IMAGE > 128 << 20:
        raise ValueError("wrong chain allocation")
    device, kernels = open_device(code)
    w = TURN
    with ExitStack() as release:
        queue = Queue(kernels, release)
        q = queue.q
        inbox, out, gold = queue.alloc(SOURCE), queue.alloc(IMAGE), queue.alloc(IMAGE)
        src, dst = queue.alloc(SOURCE, pinned=True), queue.alloc(IMAGE, pinned=True)
        flag = queue.alloc(4)
        ct.memmove(src, data, SOURCE)
        ok(d.cuMemcpyHtoDAsync(inbox, src, SOURCE, q))
        ok(d.cuMemsetD32Async(flag, LIMIT, 1, q))

        def turn(i):
            page = out + i * w.outbox
            state = page - w.outbox if i else inbox
            mail = inbox + 16 * w.tenants + i * w.slots * RECORD
            ok(d.cuMemsetD32Async(page, 0xA5A5A5A5, w.outbox // 4, q))
            # FUSED never accesses either the spill-plan or tile-status pointers.
            queue.launch(
                "produce",
                w.slots,
                (state, mail, page, 0, 0),
                (w.tenants, 1, w.width, w.width, 0),
            )

        def compare():
            queue.launch(
                "compare_all", (IMAGE // 4 + 63) // 64, (gold, out, flag), (IMAGE // 4,)
            )

        # The baseline comes from this GPU, not from the lab oracle. No CPU
        # reads the page that becomes the next turn's authority.
        for i in range(STEPS):
            turn(i)
        ok(d.cuMemcpyDtoDAsync(gold, out, IMAGE, q))
        queue.fence()

        def capture(begin, end):
            ok(
                d.cuStreamBeginCapture(
                    q, d.CUstreamCaptureMode.CU_STREAM_CAPTURE_MODE_THREAD_LOCAL
                )
            )
            for i in range(begin, end):
                turn(i)
            if end == STEPS:
                # Include the same full-image equality check in BOTH timings.
                compare()
            graph = ok(d.cuStreamEndCapture(q))
            exec_graph = ok(d.cuGraphInstantiate(graph, 0))
            ok(d.cuGraphDestroy(graph))
            release.callback(ok_free, d.cuGraphExecDestroy, exec_graph)
            return exec_graph

        arms = {
            "joined": [capture(0, STEPS)],
            "separate": [capture(i, i + 1) for i in range(STEPS)],
        }

        def measure(arm, count):
            graphs = arms[arm]
            process, thread, start = process_time_ns(), thread_time_ns(), monotonic_ns()
            for _ in range(count):
                for executable in graphs:
                    ok(d.cuGraphLaunch(executable, q))
                queue.fence()
            elapsed = monotonic_ns() - start
            cpu = thread_time_ns() - thread
            total = process_time_ns() - process
            return {
                "method": arm,
                "launches": len(graphs),
                "chains": count,
                "wall_ns": elapsed,
                "thread_ns": cpu,
                "process_ns": total,
            }

        rows = [measure(arm, 8) for arm in arms]
        rows.extend(measure(arm, REPLAYS) for arm in ORDER)
        check = ct.c_uint32(0)
        ok(d.cuMemcpyDtoH(ct.addressof(check), flag, 4))
        if check.value != LIMIT:
            raise ValueError(f"chain image mismatch at word {check.value}")
        ok(d.cuMemsetD32Async(out + IMAGE - 4, 0, 1, q))
        compare()
        ok(d.cuMemcpyDtoHAsync(dst, gold, IMAGE, q))
        queue.fence()
        ok(d.cuMemcpyDtoH(ct.addressof(check), flag, 4))
        if check.value != IMAGE // 4 - 1:
            raise ValueError("missing final guard control")
        return device, [(rows, ct.string_at(dst, IMAGE))]
