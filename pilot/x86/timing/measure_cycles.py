"""Measure both new schedules on one representative of each topology group."""
import subprocess as sp
import tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
    exe=Path(d)/'cycle_sum'
    asm=sp.check_output(['python3',here/'unseen.py'])
    sp.run(['cc','-O2',here/'cycle_sum.c','-x','assembler','-','-o',exe],input=asm,check=True)
    for cpu,pmu in ((0,'cpu_core'),(4,'cpu_atom'),(12,'cpu_atom')):
        typ=(Path('/sys/devices')/pmu/'type').read_text().strip()
        data=sp.check_output(['taskset','-c',str(cpu),exe,typ])
        with (here/'results'/f'cycles-{cpu}.csv').open('xb') as f:f.write(data)
