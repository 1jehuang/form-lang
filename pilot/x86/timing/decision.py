"""Hot-sum interval decisions. Radius is a hypothesis, not a guarantee."""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent

def predict(a_ps,b_ps,radius_ps):
    if min(a_ps,b_ps,radius_ps)<0: raise ValueError('negative timing')
    if a_ps+2*radius_ps<b_ps: return 'a'
    if b_ps+2*radius_ps<a_ps: return 'b'
    return 'abstain'

def forecast():
    p=json.loads((HERE/'profile.json').read_text())['predictions']
    for o in (0,8,16,24):
        a,b=[p[f'FormLang-{n}:{o}'][2] for n in ('fixed','peeled')]
        yield dict(offset=o,a_ps=a,b_ps=b,radius_ps=500,decision=predict(a,b,500))

if __name__=='__main__': print(json.dumps(list(forecast()),indent=2))
