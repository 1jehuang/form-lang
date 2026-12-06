"""Frozen predictors for the hot 512-word sum pilot; units are ps/call."""
import hashlib
import json
import re
import statistics as s
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
RACE = HERE.parent / 'race'
WRAPPERS = {'Rust-dispatch': 'Rust-fixed', 'FormLang-slice': 'FormLang-peeled'}
NAMES = ('Rust-original', 'Rust-dynamic', 'asm-dynamic', 'Rust-fixed', 'FormLang-fixed', 'FormLang-peeled', *WRAPPERS)
OFFSETS = (0, 8, 16, 24)


def read(path):
    samples = {}
    for line in path.read_text().splitlines():
        if m := re.match(r'offset=(\d+)B', line):
            offset = int(m[1])
        if m := re.fullmatch(r'(\S+)\s+median (\d+)\.(\d{3}) ns/call range .*', line):
            key = m[1], offset
            if key in samples:
                raise ValueError(f'duplicate: {key}')
            samples[key] = int(m[2])*1000 + int(m[3])
    if set(samples) != {(n,o) for n in NAMES for o in OFFSETS}:
        raise ValueError(f'incomplete or unknown case in {path}')
    return samples


def fit():
    train = [read(RACE/'results'/f'run{i}.txt') for i in (1,2,3)]
    result = {}
    for name in NAMES:
        for offset in OFFSETS:
            cols = [[], [], []]
            for run in train:
                for (n,o), t in run.items():
                    if n in WRAPPERS:
                        continue
                    cols[0].append(t)
                    if n == WRAPPERS.get(name,name):
                        cols[1].append(t)
                        if o == offset:
                            cols[2].append(t)
            result[f'{name}:{offset}'] = [round(s.median(c)) for c in cols]
    return dict(elf_sha256=hashlib.sha256((RACE/'target/release/form-sum-race').read_bytes()).hexdigest(), unit='ps/call', columns=['constant','leaf','leaf+alignment'], predictions=result)


def score(files):
    p = json.loads((HERE/'profile.json').read_text())['predictions']
    runs = [read(f) for f in files]
    for scope in ('all','wrappers'):
        errors = [[],[],[]]
        for run in runs:
            for (n,o), t in run.items():
                if scope == 'wrappers' and n not in WRAPPERS:
                    continue
                for i, v in enumerate(p[f'{n}:{o}']):
                    errors[i].append(abs(v-t))
        print(scope,'cases',len(errors[0]),'MAE ps',[round(s.mean(e)) for e in errors],'max ps',[max(e) for e in errors])
    a,b = WRAPPERS
    wins = [(p[f'{a}:{o}'][2]-p[f'{b}:{o}'][2])*(r[a,o]-r[b,o])>0 for r in runs for o in OFFSETS]
    print('dispatch winner predictions:',sum(wins),'/',len(wins))


if __name__ == '__main__':
    if sys.argv[1:] == ['fit']:
        print(json.dumps(fit(),indent=2,sort_keys=True))
    elif sys.argv[1:2] == ['score'] and len(sys.argv)>2:
        score(list(map(Path,sys.argv[2:])))
    else:
        sys.exit('usage: profile.py fit | score RUN.txt ...')
