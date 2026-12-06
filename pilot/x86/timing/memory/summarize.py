"""Validate the observation contract and report per-size latency distributions."""
import csv
import statistics
import sys
from collections import defaultdict

rows = defaultdict(list)
with open(sys.argv[1], newline='') as src:
    for row in csv.DictReader(src):
        size, loads, elapsed = (int(row[k]) for k in ('bytes', 'loads', 'elapsed_ns'))
        assert row['cpu_before'] == row['cpu_after'] == '12'
        assert loads >= size // 64 and loads % (size // 64) == 0
        assert abs(float(row['ns_per_load']) - elapsed / loads) < 0.000001
        rows[size].append((int(row['repeat']), elapsed / loads))
assert sorted(rows) == [1024*k for k in (8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072)]
print('bytes,repeats,min_ns,median_ns,max_ns')
for size, records in sorted(rows.items()):
    assert sorted(r for r, _ in records) == list(range(1, 8))
    times = [t for _, t in records]
    print(f'{size},{len(times)},{min(times):.3f},{statistics.median(times):.3f},{max(times):.3f}')
