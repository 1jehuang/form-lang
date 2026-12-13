"""Fit cycles per step and extra cycles per boundary from controlled sweeps."""

import sys
from collections import defaultdict
from statistics import median


def fit(lines):
    data = defaultdict(list)
    for line in lines:
        n, b, s, cycles, *_ = line.split()
        n, b, s = map(int, (n, b, s))
        data[n, b, s].append(float(cycles.split("=")[1]) / (n * s))
    for n in [256, 750]:
        for s in range(1, 5):

            def measured(b, n=n, s=s):
                runs = data[n, b, s]
                if len(runs) != 9:
                    raise ValueError("incomplete calibration")
                return median(runs)

            step = measured(1)
            # Least-squares residual slope with one-block cost fixed. Hold out depth five.
            transfer = sum((b - 1) * (measured(b) - step * b) for b in (2, 12)) / (
                1 + 11**2
            )
            error = 100 * ((step * 5 + transfer * 4) / measured(5) - 1)
            print(
                f"{n} B | {s} streams | step {step:.3f} | boundary {transfer:+.3f} | depth-5 error {error:+.2f}%"
            )


if __name__ == "__main__":
    fit(sys.stdin)
