"""Prospective scores and deployment decision for the frozen schedule family."""
import csv
import json
import sys
from pathlib import Path
from statistics import median
from decision import HERE, forecast

def evaluate(files):
    rows=json.loads((HERE/'forecast.json').read_text())
    if list(forecast())!=rows: raise ValueError('forecast drift')
    hits=called=abstained=bound=total=0
    worst=0
    for path in files:
        data={}
        for row in csv.DictReader(path.open()):
            key=int(row['round']),int(row['offset']),row['variant']
            if key in data: raise ValueError('duplicate measurement')
            data[key]=int(row['ps'])
        if len(data)!=192: raise ValueError('incorrect case count')
        for f in rows:
            o=f['offset']; times={}
            for k in 'ab':
                times[k]=median(data[r,o,k] for r in range(24))
                e=abs(times[k]-f[k+'_ps']); worst=max(worst,e)
                bound+=e<=f['radius_ps']; total+=1
            d=f['decision']; abstained+=d=='abstain'
            if d!='abstain':
                called+=1; hits+=times[d]<times['b' if d=='a' else 'a']
    print(f'{hits}/{called} calls correct; {abstained} abstentions; {bound}/{total} medians within radius; max error {worst} ps')
    print('schedule transfer:', 'TEST ONLY (no hardware guarantee)' if bound==total and hits==called else 'ABSTAIN: failed prospective validation')

if __name__=='__main__':
    if len(sys.argv)<2: sys.exit('supply one or more unseen benchmark CSVs')
    evaluate(list(map(Path,sys.argv[1:])))
