# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Lower the (1,0,2) to (3,1,0) cycle, keeping an unchanged AVX2 control."""
import os
from pathlib import Path
from statistics import median
from subprocess import run, check_output
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from search import build_variants, ROOT, HERE, History
from joint.control import pre_parity, symmetric


def retest(d, fixtures):
    run(['lake','build','FormLang.Experiments.MyersFused'],cwd=ROOT,check=True)
    run(['lake','env','lean','--run',HERE/'Emit.lean',d],cwd=ROOT,check=True)
    text = pre_parity((d/'native.s').read_text())
    build_variants(d, [symmetric(text),text])
    order = [0,1,1,0]*4
    for words in fixtures:
        history = History('encoding-worker', words)
        output = check_output([d/'sweep',words],input=' '.join(map(str,order)),text=True)
        times = [[],[]]
        for i,line in zip(order, output.splitlines()[1:],strict=True):
            if not history.native(line, variant=['joint','asymmetric'][i]):
                raise RuntimeError(line)
            times[i].append(float(line.split()[4]))
        print(words.name, times, [median(v) for v in times],flush=True)


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + ':' + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        retest(Path(tmp), [Path(p).resolve() for p in sys.argv[1:]])
