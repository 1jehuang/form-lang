"""Matched live recompilation controls. Only public, fixed batches. No ELF export."""

import json
import struct
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor
from time import monotonic_ns

import compare


def trials():
    modes = ["direct", "relay", "inside"]
    for trial in range(10):
        for mode in modes:
            yield trial, mode
        modes = modes[1:] + modes[:1]
    for trial in range(4):
        yield trial, "relay4"


def relay(command, raw):
    payload = sp.run(command, input=raw, stdout=sp.PIPE, check=True, timeout=10).stdout
    if payload != raw:
        raise ValueError("KVM relay changed the request")
    return payload


def run(command, gpu, work, data):
    # Trusted parent only. KVM never appears inside the render jail. Use
    # exactly the bytes from which the device instruction tape was lowered.
    example = (gpu / "examples/palette.rs").read_bytes()
    guests = {}
    for mode in ("relay", "inside"):
        folder = work / mode
        folder.mkdir()
        guests[mode] = compare.kvm(data, gpu / "target/release/jr-gpu", mode, folder)
    with ThreadPoolExecutor(4) as pool, sp.Popen(command, stdin=sp.PIPE, stdout=sp.PIPE) as worker:
        for jobs in compare.ANSWERS:
            width, raw = compare.fixture(example, jobs)
            request = struct.pack("<II", width, 4) + raw
            for trial, mode in trials():
                if worker.stdout.readline(64) != f"ready {jobs}\n".encode():
                    raise ValueError("missing GPU worker")
                cpu = compare.cpu_ms()
                start = monotonic_ns()
                payload = raw
                if mode == "relay4":
                    pending = [pool.submit(relay, guests["relay"], raw) for _ in range(4)]
                    payload = b"".join(f.result() for f in pending)
                elif mode == "relay":
                    payload = relay(guests[mode], raw)
                elif mode == "inside":
                    payload = sp.run(
                        guests[mode], input=request, stdout=sp.PIPE, check=True, timeout=10
                    ).stdout
                    if len(payload) != 8 + jobs * (2048 + 4 * width):
                        raise ValueError("wrong KVM object stream length")
                sent = monotonic_ns()
                worker.stdin.write(payload)
                worker.stdin.flush()
                reply = worker.stdout.readline(256)
                stop = monotonic_ns()
                child = json.loads(reply)
                if child["ok"] != [jobs, trial, mode]:
                    raise ValueError("out of order or incomplete comparison")
                result = {
                    "jobs": jobs,
                    "parallel": 4 if mode == "relay4" else 1,
                    "mode": mode,
                    "trial": trial,
                    "kvm_ms": (sent - start) / 1e6 if mode != "direct" else 0,
                    "wall_ms": (stop - start) / 1e6,
                    "cpu_ms": compare.cpu_ms() - cpu + child["cpu_ms"],
                    "kernel_ms": child["kernel_ms"],
                }
                print(json.dumps(result), flush=True)
        worker.stdin.close()
        if worker.stdout.read(1) or worker.wait(timeout=5):
            raise ValueError("unexpected GPU worker termination")


def matches(answer, objects):
    import numpy as np

    return len(answer) == 8 + len(objects) and np.array_equal(
        np.frombuffer(answer, "<u4", offset=8), np.frombuffer(objects, "<u4")
    )


def live(batch, original, mode):
    if mode == "inside":
        size = 8 + batch.jobs * batch.stride
        answer = sys.stdin.buffer.read(size)
        if len(answer) != size:
            raise ValueError("incomplete KVM reference")
        batch.request = original
    else:
        batch.request = sys.stdin.buffer.read(len(original))
        if batch.request != original:
            raise ValueError("unexpected Warp request")
    if mode == "direct":
        batch.checked()  # Standalone Warp overlaps the CPU and GPU.
    else:
        batch.poison()
        batch.gpu()
        batch.complete()
        if mode in ("relay", "relay4"):
            batch.reference(4)  # Same ordering as the GPU guest.
        elif not matches(answer, batch.objects):
            raise ValueError("GPU disagrees with KVM compiler")
    return batch.times["device"]


def device(workload):
    # Runs only in the device jail. One reaped CPU compiler for every GPU
    # compile: either inside KVM or inside this jail. Never accept a digest
    # in lieu of a fresh complete CPU result.
    for jobs in compare.ANSWERS:
        batch = workload(jobs)
        original = batch.request
        for trial, mode in trials():
            cpu = compare.cpu_ms()
            print("ready", jobs, flush=True)
            count = 4 if mode == "relay4" else 1
            kernel = sum(live(batch, original, mode) for _ in range(count))
            report = {
                "ok": [jobs, trial, mode],
                "cpu_ms": compare.cpu_ms() - cpu,
                "kernel_ms": kernel / 1e6,
            }
            print(json.dumps(report), flush=True)
            compare.verify(jobs, batch.objects)
