"""Second, independent test: piecewise linear interpolation, never extrapolate."""
import csv
import json
import statistics
import sys
from pathlib import Path
import probe
from model import HERE, CPUS, observations

NEW = (7,9,11,13,14)

def interpolate(points,n):
    lo=max(k for k in points if k<=n); hi=min(k for k in points if k>=n)
    if lo==hi: return points[lo]
    return points[lo]+(points[hi]-points[lo])*(n-lo)/(hi-lo)

def forecasts():
    data=observations(HERE/'samples.csv')
    return {str(c):{str(n):interpolate({k:v for (cpu,k),v in data.items() if cpu==c},n) for n in NEW} for c in CPUS}

def scores():
    frozen=json.loads((HERE/'frozen.json').read_text()); assert frozen==forecasts()
    with (HERE/'interpolation.csv').open() as f:rows=list(csv.DictReader(f))
    for c in CPUS:
        errors=[]
        for n in NEW:
            g=[r for r in rows if int(r['cpu'])==c and int(r['chains'])==n];assert len(g)==len(set(r['repeat'] for r in g))==9
            actual=statistics.median(int(r['cycles'])/int(r['adds']) for r in g)
            errors.append(abs(actual-frozen[str(c)][str(n)])/actual)
        yield c, statistics.mean(errors), max(errors)

if __name__=='__main__':
    if sys.argv[1:]==['freeze']:print(json.dumps(forecasts(),indent=2))
    elif sys.argv[1:]==['collect']:
        # Same generator and protocol, different chain counts and a distinct output.
        probe.CHAINS=NEW
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            probe.__file__=str(Path(d)/'probe.py');probe.main()
            with (HERE/'interpolation.csv').open('xb') as f:f.write((Path(d)/'samples.csv').read_bytes())
    elif sys.argv[1:]==['score']:
        for c,avg,worst in scores(): print(c,'mean',avg,'worst',worst,'qualified',worst<=0.05)
    else:sys.exit('use freeze, collect or score')
