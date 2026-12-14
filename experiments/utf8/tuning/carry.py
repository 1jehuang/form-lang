"""Replay every GPU sign-bit survivor in the dense core of the old control."""
from pathlib import Path
import os, subprocess

ref = Path('before.s').read_text()
ops = {'avgub':'vpavgb','subusb':'vpsubusb','maxub':'vpmaxub','minsb':'vpminsb','or':'vpor'}
for row in (Path(__file__).resolve().parents[1]/'discovery/results.txt').read_text().splitlines():
    if not row.endswith(' 128'): continue
    _,merge,q,a,r,b,_ = row.split()
    s = ref.replace('sub2: .byte 96','sub2: .byte '+a).replace('sub3: .byte 112','sub3: .byte '+b)
    s = s.replace('vpsubusb ymm2,',ops[q]+' ymm2,').replace('vpsubusb ymm3,',ops[r]+' ymm3,')
    s = s.replace('vpor ymm2, ymm2, ymm3',ops[merge]+' ymm2, ymm2, ymm3')
    if b=='15':
        s = s.replace('vpbroadcastb ymm13, byte ptr [rip+sub3]','').replace('ymm13','ymm8')
    Path('candidate.s').write_text(s)
    subprocess.run(['g++','candidate.s','cmp.o','prior.o','single.o','simdutf.o','-o','candidate'],check=True)
    out = subprocess.check_output(['taskset','-c',os.getenv('CPU','3'),'./candidate','quick'],text=True)
    print(merge,q,a,r,b,*(line.split()[-1] for line in out.splitlines()[1:]),flush=True)
