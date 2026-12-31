"""Public known-answer controls. No network, GPU, local Rust build or object execution."""

import argparse
import json
import os
import resource
import struct
import subprocess as sp
import time
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

# Fixed inputs and complete object streams from pilot.py warp-batch. Check the
# input too, so a new example or a different request ABI cannot silently win.
ANSWERS = {
    1: (
        "f48cf85943eb2890b1de2c8b1b492adfcad972a69e331dbe35a3c45a987f404f",
        "c586f07fe73e671cff50de856a73e0dc74ec78da2f28ebc6a3938a4f0fa74f51",
    ),
    256: (
        "796896334900c5195c63d924e0ff7f4c7532d499fb8bbe581041bbb276f2922b",
        "fbbc2f3f4937a0bfc7487198f89dc8a37a7f3c1357b4544725bbda95a49c46b8",
    ),
    1024: (
        "0682ca9b546f36fc58912eb2a8cb502a1c1d59203910b29df175f27d5f405552",
        "59952a2e1df5595e3d9a1a672acc8b0643efb1c0cb4abf43d9cada30ea874c12",
    ),
}


def fixture(example, jobs):
    start = example.index(b"const fn color(")
    source = example[start : example.index(b"\n}", start) + 2]
    width = 262144 if jobs == 1 else 1024
    sources = (
        [source]
        if jobs == 1
        else [
            source.replace(b"color", f"c{i}".encode()).replace(b"77 * r", f"{77 + i} * r".encode())
            for i in range(jobs)
        ]
    )
    request = b"".join(struct.pack("<III1024s", len(s), width, 256, s) for s in sources)
    if sha256(request).hexdigest() != ANSWERS[jobs][0]:
        raise ValueError("changed Warp request")
    return width, request


def verify(jobs, objects):
    if sha256(objects).hexdigest() != ANSWERS[jobs][1]:
        raise ValueError("wrong Warp object stream")


def jail(binary, *, fixed=False):
    # No render device. This reference uses threads, not child processes.
    # Run it as the namespace's PID 1 so wait accounting actually includes it.
    # The default bwrap helper can exit before it reaps the compiler.
    # fmt: off
    return [
        "/usr/bin/timeout", "-k", "1s", "15s", "/usr/bin/prlimit", "--cpu=12", "--core=0",
        "--nofile=128", "--fsize=1073741824", "--as=4294967296", "--", "/usr/bin/bwrap",
        "--die-with-parent", "--new-session", "--unshare-all", "--unshare-user", "--disable-userns",
        "--as-pid-1", "--cap-drop", "ALL", "--clearenv", "--setenv", "HOME", "/tmp",
        "--ro-bind", "/usr/lib", "/usr/lib", "--symlink", "usr/lib", "/lib",
        "--ro-bind", "/lib64", "/lib64", "--dev", "/dev",
        *([] if fixed else ["--proc", "/proc"]),
        "--size", "8388608", "--perms", "0700", "--tmpfs", "/tmp", "--chdir", "/tmp",
        "--ro-bind", binary, "/fixture" if fixed else "/jr-gpu", "--remount-ro", "/", "--",
        *(["/fixture"] if fixed else ["/jr-gpu", "warp-reference"]),
    ]
    # fmt: on


def kvm(data, binary, mode, work):
    options = ["--kvm", "--memory", "128", "--output-bytes", "26000000"]
    if mode == "adapter":
        # Only the trusted, locally published adapter, never a downloaded VM.
        boot = [work / "form-os", *options, "linux"]
    else:
        # A warm service admits the release once, just like GPU setup. Launch
        # exactly those checked bytes, not paths re-opened in the live build.
        for name, body in data.items():
            (work / name).write_bytes(body)
        (work / "form-kernel").chmod(0o500)
        boot = [work / "form-kernel", *options, "--stdin"]
        if mode == "relay":
            return [*boot, "--file", "/init", work / "form-fip", "--", "/init", "relay"]
        boot += ["--file", "/bin/fip", work / "form-fip"]
    script = "set -o pipefail; /bin/fip relay | /jr-gpu warp-reference"
    if mode == "reuse":
        # A single public fixture, not state shared across different accounts.
        script = "set -o pipefail; /bin/fip relay > /tmp/job;" + (
            " /bin/fip relay < /tmp/job | /jr-gpu warp-reference;" * 4
        )
    return [*boot, "--elf", "/jr-gpu", binary, "--", "/bin/sh", "-ec", script]


def cpu_ms():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (time.process_time() + r.ru_utime + r.ru_stime) * 1000


def checked_run(cmd, request, jobs, size, repeat):
    reply = sp.run(cmd, input=request, stdout=sp.PIPE, check=True, timeout=20).stdout
    if len(reply) != repeat * size:
        raise ValueError("truncated or extra CPU response")
    for offset in range(0, len(reply), size):
        # Exclude only the reference compiler's private elapsed-time word.
        verify(jobs, memoryview(reply)[offset + 8 : offset + size])


def underflow():
    sources = (b"const fn a(i:u32)->u32 { i }", b"const fn b(i:u32)->u32 { 63-i }")
    return struct.pack("<II", 65, 4) + b"".join(
        struct.pack("<III1024s", len(s), 65, 256, s) for s in sources
    )


def measure(cmd, example, mode, rounds):
    repeat = 4 if mode == "reuse" else 1
    for jobs in ANSWERS:
        width, raw = fixture(example, jobs)
        request = struct.pack("<II", width, 4) + raw
        size = 8 + jobs * (2048 + 4 * width)

        for parallel in (1,) if mode in ("reuse", "adapter") else (1, 4):
            with ThreadPoolExecutor(parallel) as pool:
                for trial in range(rounds + 1):
                    cpu = cpu_ms()
                    start = time.monotonic_ns()
                    futures = [
                        pool.submit(checked_run, cmd, request, jobs, size, repeat)
                        for _ in range(parallel)
                    ]
                    for future in futures:
                        future.result()
                    wall = (time.monotonic_ns() - start) / 1e6
                    result = {
                        "mode": mode,
                        "jobs": jobs,
                        "parallel": parallel,
                        "repeat": repeat,
                        "trial": trial,
                        "wall_ms": wall,
                        "cpu_ms": cpu_ms() - cpu,
                        "maxrss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                    }
                    print(json.dumps(result), flush=True)
    # Single late underflow must reject the batch, with no timing word or prefix.
    p = sp.run(cmd, input=underflow(), capture_output=True, timeout=20, check=False)
    if p.returncode != 1 or p.stdout:
        raise ValueError(f"failed atomic refusal: exit={p.returncode}, bytes={len(p.stdout)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=("jail", "fixed", "kvm", "reuse", "adapter"))
    ap.add_argument("--gpu", type=Path, default=Path.home() / "justrust-clean-room/experiments/gpu")
    ap.add_argument("--images", type=Path)
    ap.add_argument("--rounds", type=int, choices=range(1, 32), default=7)
    args = ap.parse_args()
    name = "warp-fixture" if args.mode == "fixed" else "jr-gpu"
    binary = (args.gpu / "target/release" / name).resolve(strict=True)
    example = (args.gpu / "examples/palette.rs").read_bytes()
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        if args.mode in ("jail", "fixed"):
            cmd = jail(binary, fixed=args.mode == "fixed")
        else:
            import image

            images = (args.images or image.ROOT / ".lake/serverless").resolve(strict=True)
            cmd = kvm(
                image.snapshot(images),
                binary,
                args.mode,
                images if args.mode == "adapter" else Path(tmp),
            )
        measure(cmd, example, args.mode, args.rounds)


if __name__ == "__main__":
    main()
