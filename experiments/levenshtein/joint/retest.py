# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Interleave all joint schedules in one process, logging every timing."""
from pathlib import Path
import os
import statistics
from subprocess import run, check_output
import sys
import tempfile
from compare import rewrite

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from search import build_variants, ROOT, HERE, History


def retest(d, fixtures):
    run(['lake','build','FormLang.Experiments.MyersFused'],cwd=ROOT,check=True)
    run(['lake','env','lean','--run',HERE/'Emit.lean',d],cwd=ROOT,check=True)
    text = (d/'native.s').read_text()
    build_variants(d, (rewrite(text, i) for i in range(4)))
    order = [0,1,2,3,3,2,1,0] * 4
    for words in fixtures:
        history = History('joint-worker', words)
        output = check_output([d/'sweep',words],input=' '.join(map(str,order)),text=True)
        times = [[] for _ in range(4)]
        for i,line in zip(order, output.splitlines()[1:],strict=True):
            if not history.native(line, variant=str(i)):
                raise RuntimeError(line)
            times[i].append(float(line.split()[4]))
        print(words.name, times, [statistics.median(v) for v in times])


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + ':' + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        retest(Path(tmp), [Path(p).resolve() for p in sys.argv[1:]])
