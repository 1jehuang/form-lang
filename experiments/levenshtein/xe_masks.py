# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Compare the native Form Xe3 predicate to masks.cl on an Arc B390."""
import argparse
import random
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


def binaries(tune):
    env = dict(os.environ, PATH=str(Path.home()/'.elan/bin') + ':' + os.environ['PATH'])
    sp.run(['lake', 'build', 'FormLang.Experiments.XeMasks'], cwd=ROOT, env=env, check=True)
    source = sp.check_output(['lake', 'env', 'lean', '--run', HERE/'EmitXe.lean'] + (['--tune'] if tune else []),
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
        for block in source.strip().removeprefix('@').split('\n@'):
            name, body = block.split('\n', 1)
            asm.write_text(''.join(lines[:17]) + body.rstrip() + '\n' + ''.join(lines[20:]))
            ocloc('asm', '-file', 'xe.bin', '-dump', 'dump')
            result = dump/'xe.bin'
            yield name, result.read_bytes()
            result.unlink()


def compare(tune):
    gpu = next((d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU)
                if 'Intel' in d.vendor and 'B390' in d.name), None)
    if gpu is None:
        raise RuntimeError('this native experiment targets Intel Arc B390 only')
    ctx = cl.Context([gpu])
    queue = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
    kernels = {'OpenCL C': cl.Program(ctx, (HERE/'masks.cl').read_text()).build().screen}
    for name, device_binary in binaries(tune):
        kernels[name] = cl.Program(ctx, [gpu], [device_binary]).build().screen
    expected = np.zeros(SIZE, np.uint8)
    expected[[3492, 3493, 3561, 3586, 8986, 9611, 21361, 21986]] = 1
    out = np.empty_like(expected)
    buf = cl.Buffer(ctx, cl.mem_flags.WRITE_ONLY, out.nbytes)
    history = History('xe-mask-tune' if tune else 'xe-mask-comparison')
    rng = random.Random(135)

    def measure(names, phase, trials):
        times = {name: [] for name in names}
        order = list(names)
        for trial in range(trials + 10):
            if trial % 2 == 0:
                rng.shuffle(order)
            else:
                order.reverse()
            for name in order:
                # Poison every byte so skipped stores cannot pass the comparison.
                cl.enqueue_fill_buffer(queue, buf, np.uint8(0xff), 0, out.nbytes)
                event = kernels[name](queue, out.shape, None, buf)
                cl.enqueue_copy(queue, out, buf).wait()
                np.testing.assert_array_equal(out, expected, err_msg=name)
                if trial >= 10:
                    times[name].append((event.profile.end - event.profile.start)/1e6)
        for name, samples in times.items():
            history.record(name, gpu=gpu.name, candidates=SIZE, survivors=8, n=len(samples),
                           kernel_ms=median(samples), samples_ms=samples, phase=phase,
                           validation='full hit bitmap', proof='native kernel not formally verified')
        ranked = sorted(times, key=lambda key: median(times[key]))
        for name in ranked[:8]:
            print(phase, name, median(times[name])*1000, 'us kernel median', flush=True)
        return ranked

    if tune:
        sweep = measure(kernels, 'sweep', 30)
        controls = ['OpenCL C', 'Form packed']
        finalists = [key for key in sweep if key not in controls][:4]
        measure(controls + finalists, 'retest', 200)
    else:
        for i in range(5):
            measure(kernels, f'comparison-{i+1}', 100)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tune', action='store_true', help='test register, schedule and arithmetic variants')
    compare(parser.parse_args().tune)
