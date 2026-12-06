"""One scoped question in, one unit-tagged decision out. No silent extrapolation."""
import argparse
import json
from model import AddModel, HERE, HELD_OUT


def query(report, cpu, chains, workload):
    result = {'workload':workload,'cpu':cpu,'chains':chains,'status':'abstain'}
    profile = report['profiles'].get(str(cpu))
    if workload != 'hot-register-vpaddq-ymm-120' or profile is None or chains not in (1,*HELD_OUT,15):
        return {**result,'reason':'outside measured domain'}
    err = profile['max_absolute_relative_error']
    if err > 0.05:
        return {**result,'reason':'core failed holdout criterion','worst_holdout_relative_error':err}
    return {**result,'status':'empirical_prediction','value':AddModel(**profile['parameters']).predict(chains),
            'unit':report['unit'],'worst_holdout_relative_error':err}


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cpu',required=True,type=int); p.add_argument('--chains',required=True,type=int)
    p.add_argument('--workload',required=True)
    print(json.dumps(query(json.loads((HERE/'observed.json').read_text()),**vars(p.parse_args()))))
