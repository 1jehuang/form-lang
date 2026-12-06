"""Two calibration anchors per CPU; no fitting against validation chain counts."""
import csv
import json
import statistics
from dataclasses import asdict, dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
CPUS = (0, 4, 12)
HELD_OUT = (2, 3, 4, 5, 6, 8, 10, 12)


@dataclass(frozen=True)
class AddModel:
    serial_cycles_per_add: float
    saturated_cycles_per_add: float

    def predict(self, chains: int) -> float:
        if chains not in (1, *HELD_OUT, 15):
            raise ValueError('unvalidated chain count')
        return max(self.serial_cycles_per_add / chains, self.saturated_cycles_per_add)


def observations(path):
    groups = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            cpu, chains, repeat, cycles, adds = (int(row[k]) for k in ('cpu','chains','repeat','cycles','adds'))
            group = groups.setdefault((cpu, chains), {})
            if repeat in group or min(cycles, adds) <= 0:
                raise ValueError('duplicate or invalid measurement')
            group[repeat] = cycles / adds
    expected = {(c,n) for c in CPUS for n in (1,*HELD_OUT,15)}
    if groups.keys() != expected or any(len(g)<5 for g in groups.values()):
        raise ValueError('incomplete sweep')
    return {k:statistics.median(v.values()) for k,v in groups.items()}


def evaluate(data):
    profiles = {}
    for cpu in CPUS:
        model = AddModel(data[cpu,1], data[cpu,15])
        rows = []
        for n in HELD_OUT:
            actual, pred = data[cpu,n], model.predict(n)
            rows.append(dict(chains=n, observed=actual, predicted=pred, relative_error=abs(actual-pred)/actual))
        profiles[cpu] = dict(parameters=asdict(model), held_out=rows,
            mean_absolute_relative_error=statistics.mean(r['relative_error'] for r in rows),
            max_absolute_relative_error=max(r['relative_error'] for r in rows))
    return dict(unit='user_core_cycles_per_vector_add', profiles=profiles)


if __name__ == '__main__':
    print(json.dumps(evaluate(observations(HERE/'samples.csv')), indent=2))
