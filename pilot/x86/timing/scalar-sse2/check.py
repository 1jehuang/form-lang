"""Collect paired PMU samples and check a conditional release refutation in Lean."""
import csv
import io
import subprocess as sp
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
X86 = HERE.parents[1]
sys.path.insert(0, str(X86))
from check_bytes import extract


def run(out):
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / 'compare'
        asm = '.intel_syntax noprefix\n' + (X86/'native/src/checked.S').read_text().replace('{mutant}', '0') + (X86/'native/src/leaf.S').read_text()
        for wrapper, target in [('form_fixed_sum','form_sum'), ('form_aligned_sum','form_sum_pair')]:
            asm += f'\n.globl {wrapper}\n{wrapper}:\n mov esi,512\n jmp {target}\n'
        asm += '.section .note.GNU-stack,"",@progbits\n'
        sp.run(['cc','-O2',HERE.parent/'cycle_sum.c','-x','assembler','-','-o',exe],input=asm.encode(),check=True)
        elf = exe.read_bytes()
        proof = 'import FormLang.Experiments.ScalarSimdRelease\n'
        for sym, ns in [('form_sum','X86SliceSumFn'),('form_sum_pair','X86PairSum')]:
            bs = list(extract(elf,sym,None))
            proof += f'example : ({bs} : List UInt8) = FormLang.{ns}.certifiedBytes := by decide\n'
        sp.run(['lake','env','lean','--stdin'], cwd=X86.parents[1], input=proof.encode(), check=True)
        typ = Path('/sys/devices/cpu_core/type').read_text().strip()
        raw = sp.check_output(['taskset','-c','0',exe,typ], text=True)
        rows = list(csv.DictReader(io.StringIO(raw)))
        for offset in (0,8,16,24):
            def samples(v):
                group = [r for r in rows if r['variant']==v and int(r['offset'])==offset]
                assert sorted(int(r['round']) for r in group)==list(range(15))
                assert all(int(r['cpu'])==0 and int(r['calls'])==16384 for r in group)
                return [int(r['cycles']) for r in group]
            scalar, pair = samples('a'), samples('b')
            print(f'offset {offset}: scalar min {min(scalar)/16384:.2f}, SSE2 max {max(pair)/16384:.2f} measured batch cycles/call')
        with out.open('x') as f: f.write(raw)

if __name__=='__main__': run(Path(sys.argv[1]))
