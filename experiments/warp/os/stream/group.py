"""Rotate a preloaded KVM relay next to each native case. No guest or object paths from clients."""

import json
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor
from time import monotonic_ns

SHAPES = {1: (1, 4, 32), 256: (1, 4, 7), 1024: (1,)}


def schedule(slots, posts):
    modes = ["stream", "kvm", "reset"]
    if slots == posts == 1:
        modes.append("direct")
    # One warmup per path. Balance every position twice, including the
    # uninterrupted control where there are four competitors.
    for trial in range(1 + 2 * len(modes)):
        for mode in modes:
            yield trial, mode
        modes = modes[1:] + modes[:1]


def run(command, gpu, directory, data, jobs, slots):
    # Trusted parent. Neither the render device nor the CPU answer enters KVM.
    import compare
    import pairs

    directory.mkdir()
    kvm = compare.kvm(data, gpu / "target/release/jr-gpu", "relay", directory)
    example = (gpu / "examples/palette.rs").read_bytes()
    raw = compare.fixture(example, jobs)[1]
    with (
        ThreadPoolExecutor(4) as pool,
        sp.Popen(command, stdin=sp.PIPE, stdout=sp.PIPE) as worker,
    ):
        for n in SHAPES[jobs]:
            msg = raw * n
            for trial, mode in schedule(slots, n):
                if mode == "kvm":
                    if worker.stdout.readline(64) != b"ready\n":
                        raise ValueError("missing grouped control")
                    cpu = compare.cpu_ms()
                    start = monotonic_ns()
                    if slots == 1:
                        payload = pairs.relay(kvm, msg)
                    else:
                        futures = [
                            pool.submit(pairs.relay, kvm, msg) for _ in range(slots)
                        ]
                        payload = b"".join(f.result() for f in futures)
                    sent = monotonic_ns()
                    worker.stdin.write(payload)
                    worker.stdin.flush()
                    line = worker.stdout.readline(16384)
                    end = monotonic_ns()
                    row = json.loads(line)
                    row["kvm_ms"] = (sent - start) / 1e6
                    row["wall_ms"] = (end - start) / 1e6
                    row["cpu_ms"] += compare.cpu_ms() - cpu
                else:
                    row = json.loads(worker.stdout.readline(16384))
                if (
                    row["path"],
                    row["jobs"],
                    row["posts"],
                    row["parallel"],
                    row["trial"],
                ) != (mode, jobs, n, slots, trial):
                    raise ValueError("incomplete or reordered comparison")
                if worker.stdout.readline(64) != b"verified\n":
                    raise ValueError("missing known-answer check")
                print(json.dumps(row), flush=True)
        worker.stdin.close()
        if worker.stdout.read(1) or worker.wait(timeout=5):
            raise ValueError("unexpected grouped control termination")
