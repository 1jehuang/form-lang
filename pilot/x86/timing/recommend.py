"""Empirical decision for the *named pilot only*, not arbitrary machine code."""
import argparse
import csv
import json
from decision import HERE,predict
from profile import read,WRAPPERS,OFFSETS


def recommend(cpu, words, offset, workload, cache, artifact, microcode):
    profile=json.loads((HERE/'profile.json').read_text())
    if (artifact!=profile['elf_sha256'] or microcode!='0x11c' or words!=512 or
            offset not in OFFSETS or cache!='hot' or workload!='race-dispatch'):
        return 'abstain: workload or machine condition outside validation'
    root=HERE/'core-results'
    with (root/'score.csv').open() as f:
        record=next((r for r in csv.DictReader(f) if int(r['cpu'])==cpu),None)
    if not record or record['covered']!=record['total'] or record['correct']!=record['called']:
        return 'abstain: core failed or lacks independent validation'
    train=read(root/f'train-{cpu}.txt'); x,y=WRAPPERS
    pick=predict(train[WRAPPERS[x],offset],train[WRAPPERS[y],offset],500)
    return {'a':x,'b':y,'abstain':'abstain: prediction intervals overlap'}[pick]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('cpu','words','offset'):p.add_argument('--'+arg,type=int,required=True)
    for arg in ('workload','cache','artifact','microcode'):p.add_argument('--'+arg,required=True)
    print(recommend(**vars(p.parse_args())))
