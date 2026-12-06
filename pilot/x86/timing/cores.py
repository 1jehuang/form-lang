"""Per-logical-core calibration; six leaves train, two wrappers test. No extrapolation."""
import json
import hashlib
import os
import subprocess
import sys
from pathlib import Path
from statistics import mean
from profile import HERE,RACE,read,WRAPPERS,OFFSETS
from decision import predict

elf=RACE/'target/release/form-sum-race'
folder=HERE/'core-results'

def collect():
    if hashlib.sha256(elf.read_bytes()).hexdigest()!=json.loads((HERE/'profile.json').read_text())['elf_sha256']: raise ValueError('wrong artifact')
    folder.mkdir(exist_ok=True)
    # Capture two sweeps in opposite core order. Never overwrite observations.
    for label,cores in [('train',sorted(os.sched_getaffinity(0))),('test',sorted(os.sched_getaffinity(0),reverse=True))]:
        for cpu in cores:
            data=subprocess.check_output(['taskset','-c',str(cpu),str(elf)])
            with (folder/f'{label}-{cpu}.txt').open('xb') as f: f.write(data)

def score():
    print('cpu,called,correct,abstained,covered,total,mae_ps,max_ps')
    for src in sorted(folder.glob('train-*.txt'),key=lambda p:int(p.stem.split('-')[-1])):
        cpu=int(src.stem.split('-')[-1]); train=read(src); test=read(folder/f'test-{cpu}.txt')
        errors=[];called=hits=0
        for o in OFFSETS:
            x,y=WRAPPERS
            a,b=[train[WRAPPERS[n],o] for n in (x,y)]
            pred=predict(a,b,500); called+=pred!='abstain'
            hits+=((pred=='a' and test[x,o]<test[y,o]) or (pred=='b' and test[y,o]<test[x,o]))
            errors.extend([abs(a-test[x,o]),abs(b-test[y,o])])
        print(cpu,called,hits,4-called,sum(x<=500 for x in errors),len(errors),round(mean(errors)),max(errors),sep=',')

if __name__=='__main__':
    if sys.argv[1:]==['collect']:collect()
    elif sys.argv[1:]==['score']:score()
    else:sys.exit('use collect or score')
