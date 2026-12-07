#!/usr/bin/env python3
"""Compare live Linux reports with the actual Lean definitions, fail on mismatch."""
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CPU = Path('/sys/devices/system/cpu')
def text(p): return p.read_text().strip()
def mask(s):
    out = []
    for part in s.split(','):
        ends = list(map(int, part.split('-')))
        out.extend(range(ends[0], ends[-1]+1))
    return out

def main():
    if text(Path('/sys/class/dmi/id/product_name')) != 'XPS 14 DA14260' or mask(text(CPU/'online')) != list(range(16)):
        raise SystemExit('target or online CPU set does not match')
    blocks = [dict((k.strip(), v.strip()) for k,v in (line.split(':',1) for line in b.splitlines() if ':' in line)) for b in text(Path('/proc/cpuinfo')).split('\n\n')]
    if sorted(int(b['processor']) for b in blocks) != list(range(16)) or any(b['model name'] != 'Intel(R) Core(TM) Ultra X9 388H' for b in blocks):
        raise SystemExit('processor inventory mismatch')
    lean = ['import FormLang.Hardware.Xps388H','open FormLang.Hardware.Xps388H']
    flags = sorted(set.intersection(*(set(b['flags'].split()) for b in blocks)))
    lean.append(f'example : requiredFlags.all (fun f => ({json.dumps(flags)} : List String).contains f) = true := by decide')
    for n in range(16):
        rows=[]
        for p in sorted((CPU/f'cpu{n}/cache').glob('index*')):
            size=text(p/'size')
            if not size.endswith('K'): raise ValueError(size)
            rows.append('⟨%d,%s,%d,%d,%s⟩' % (int(text(p/'level')),json.dumps(text(p/'type')),int(size[:-1]),int(text(p/'coherency_line_size')),mask(text(p/'shared_cpu_list'))))
        lean.append(f'example : reportedCaches {n} = [{", ".join(rows)}] := by decide')
    subprocess.run(['lake','build','FormLang.Hardware.Xps388H'],cwd=ROOT,check=True)
    subprocess.run(['lake','env','lean','--stdin'],cwd=ROOT,input='\n'.join(lean),text=True,check=True)
    print('Matched host model, required flags and cache reports across all 16 online CPUs.')
if __name__=='__main__': main()
