import sys
import time

from levenshtein import distances

words = sys.argv[1:]
for _ in range(4):
    start = time.perf_counter()
    out = distances(words)
    elapsed = time.perf_counter() - start
    print(elapsed * 1000, sum(out))
