# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""GPU synthesis of the Myers Xh recurrence. Hits require 64-bit verification."""
from pathlib import Path
from time import perf_counter
import numpy as np
import pyopencl as cl
from lev_history import History

OPS = ('vpand', 'vpor', 'vpxor', 'vpandn', 'vpaddq', 'vpsubq')


def decode(code, count):
    seq = []
    for n in range(2, count+2):
        code, op = divmod(code, 6)
        code, x = divmod(code, n)
        code, y = divmod(code, n)
        seq.append((OPS[op], x, y))
    return seq


def dispatch(queue, screen, size, count):
    # This search expects at most one hit. Keep room for unexpected hits
    # without copying and scanning one byte per candidate on the host.
    hits = np.zeros(65, dtype=np.uint32)
    buf = cl.Buffer(queue.context, cl.mem_flags.READ_WRITE | cl.mem_flags.COPY_HOST_PTR,
                    hostbuf=hits)
    ev = screen(queue, (size,), None, buf, np.uint32(count), np.uint32(len(hits)-1))
    cl.enqueue_copy(queue, hits, buf).wait()
    total = int(hits[0])
    if total >= len(hits):
        raise RuntimeError(f'GPU returned {total} hits, exceeding output capacity')
    return sorted(hits[1:total+1].tolist()), (ev.profile.end-ev.profile.start)/1e6


def search():
    history = History('xh')
    gpu = next((d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU)), None)
    if gpu is None:
        raise RuntimeError('Xh synthesis requires an OpenCL GPU')
    print(gpu.name)
    ctx = cl.Context([gpu])
    queue = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
    screen = cl.Program(ctx, Path(__file__).with_suffix('.cl').read_text()).build().screen_xh
    size = 1
    for count in range(1, 5):
        size *= 6 * (count+1)**2
        start = perf_counter()
        ids, kernel_ms = dispatch(queue, screen, size, count)
        dispatch_ms = (perf_counter()-start)*1000
        print(count, size, len(ids), kernel_ms, 'ms kernel', dispatch_ms, 'ms dispatch to IDs')
        for code in ids:
            print(code, decode(code, count))
        # Commutative operands are ordered by register number in the kernel.
        reference = [('vpand', 0, 1), ('vpaddq', 1, 2), ('vpxor', 1, 3), ('vpor', 0, 4)]
        expected = [reference] if count == 4 else []
        matches = [decode(code, count) for code in ids] == expected
        history.record(f'Xh {count} gates', gpu=gpu.name, candidates=size, survivors=len(ids),
                       kernel_ms=kernel_ms, dispatch_ms=dispatch_ms, reference_match=matches,
                       proof='MyersXh: isolated four-gate minimum, not GPU code')
        if not matches:
            raise RuntimeError('GPU survivors differ from the reference search')


if __name__ == '__main__':
    search()
