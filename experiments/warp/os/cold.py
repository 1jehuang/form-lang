# /// script
# requires-python = "==3.12.*"
# dependencies = ["numpy==2.5.5", "pyopencl==2026.1.5"]
# ///
"""Cold public CLI control, including a new image admission and both OpenCL builds."""

import json
import struct
import subprocess as sp
import sys
from pathlib import Path
from time import monotonic_ns

import compare


def check_tables(objects, jobs, width):
    # Independent integer arithmetic for these particular inputs only. This
    # is outside the timing window, in addition to both compilers and SHA-256.
    channel = [((v * 4 + v // 16) ** 2 + 128) // 256 for v in range(64)]
    stride = 2048 + width * 4
    for job in range(jobs):
        words = struct.unpack_from(f"<{width}I", objects, job * stride + 2048)
        for i, pixel in enumerate(words):
            r, g, b = channel[i // 4096], channel[i // 64 % 64], channel[i % 64]
            y = ((77 + job) * r + 150 * g + 29 * b) // 256
            expected = ((3 * r + y) // 4 << 16) | ((3 * g + y) // 4 << 8) | ((3 * b + y) // 4)
            if pixel != expected:
                raise ValueError(f"wrong table {job} at {i}")


def main():
    gpu = Path.home() / "justrust-clean-room/experiments/gpu"
    example = (gpu / "examples/palette.rs").read_bytes()
    pilot = Path(__file__).with_name("pilot.py")
    order = list(compare.ANSWERS)
    for trial in range(1, 4):
        for jobs in order:
            width, raw = compare.fixture(example, jobs)
            source = b"\0".join(s[:n] for n, _, _, s in struct.iter_unpack("<III1024s", raw))
            command = [sys.executable, "-B", pilot, "warp-batch", str(width)]
            start = monotonic_ns()
            data = sp.run(command, input=source, stdout=sp.PIPE, timeout=120, check=True).stdout
            compare.verify(jobs, data)
            wall = (monotonic_ns() - start) / 1e6
            if trial == 1:
                check_tables(data, jobs, width)
            print(json.dumps({"jobs": jobs, "trial": trial, "wall_ms": wall}), flush=True)
        order = order[-1:] + order[:-1]


if __name__ == "__main__":
    main()
