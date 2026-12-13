# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Compare the native Form Xe3 predicate to masks.cl on an Arc B390."""
import hashlib
import os
from pathlib import Path
from statistics import median
import subprocess as sp
import tempfile

import numpy as np
import pyopencl as cl
from lev_history import History

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SIZE = 62500


def binary():
    env = dict(os.environ, PATH=str(Path.home()/'.elan/bin') + ':' + os.environ['PATH'])
    sp.run(['lake', 'build', 'FormLang.Experiments.XeMasks'], cwd=ROOT, env=env, check=True)
    body = sp.check_output(['lake', 'env', 'lean', '--run', HERE/'EmitXe.lean'],
                           cwd=ROOT, env=env, text=True)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        (work/'shell.cl').write_bytes((HERE/'xe_shell.cl').read_bytes())
        def ocloc(*args):
            sp.run(['ocloc', *args], cwd=work, check=True)
        ocloc('compile', '-file', 'shell.cl', '-device', 'ptl', '-output_no_suffix', '-exclude_ir')
        ocloc('disasm', '-file', 'shell.bin', '-dump', 'dump')
        dump = work/'dump'
        # No stable register ABI across compiler builds. Reject any change
        # before touching the three placeholder instructions on lines 18-20.
        for name, expected in [
            ('.text.screen.asm', '124fad9dccdc2049f18d21da8d288959dae3ae616e98bfbff3ba3a0e0c8e9a58'),
            ('.ze_info', '55485d1a10810057cbb64d2a96db8c44b577f876a8518e2e971256bc6c586979')]:
            if hashlib.sha256((dump/name).read_bytes()).hexdigest() != expected:
                raise RuntimeError(f'unrecognized Xe3 shell {name}: review ABI before use')
        asm = dump/'.text.screen.asm'
        lines = asm.read_text().splitlines(keepends=True)
        lines[17:20] = [body]
        asm.write_text(''.join(lines))
        ocloc('asm', '-file', 'xe.bin', '-dump', 'dump')
        return (dump/'xe.bin').read_bytes()


def compare():
    gpu = next((d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU)
                if 'Intel' in d.vendor and 'B390' in d.name), None)
    if gpu is None:
        raise RuntimeError('this native experiment targets Intel Arc B390 only')
    ctx = cl.Context([gpu])
    queue = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
    kernels = [cl.Program(ctx, (HERE/'masks.cl').read_text()).build().screen,
               cl.Program(ctx, [gpu], [binary()]).build().screen]
    expected = np.zeros(SIZE, np.uint8)
    expected[[3492, 3493, 3561, 3586, 8986, 9611, 21361, 21986]] = 1
    out = np.empty_like(expected)
    buf = cl.Buffer(ctx, cl.mem_flags.WRITE_ONLY, out.nbytes)
    times = [[], []]
    # Poison the output so a skipped store cannot pass by matching a prior run.
    for trial in range(110):
        for i in (trial % 2, 1 - trial % 2):
            cl.enqueue_fill_buffer(queue, buf, np.uint8(0xff), 0, out.nbytes)
            event = kernels[i](queue, out.shape, None, buf)
            cl.enqueue_copy(queue, out, buf).wait()
            np.testing.assert_array_equal(out, expected)
            if trial >= 10:
                times[i].append((event.profile.end - event.profile.start)/1e6)
    history = History('xe-mask-comparison')
    for name, samples in zip(('OpenCL C', 'Form xe!'), times):
        print(name, median(samples)*1000, 'us kernel median')
        history.record(name, gpu=gpu.name, candidates=SIZE, survivors=8, n=len(samples),
                       kernel_ms=median(samples), samples_ms=samples, validation='full hit bitmap',
                       proof='native kernel not formally verified')


if __name__ == '__main__':
    compare()
