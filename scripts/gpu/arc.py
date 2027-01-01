# /// script
# requires-python = "==3.12.*"
# dependencies = ["numpy==2.5.5", "pyopencl==2026.1.5"]
# ///
"""Build only reviewed GPU fixtures, run isolated, verify after process exit."""

import fcntl
import json
import os
import struct
import subprocess
import sys
import sysconfig
from pathlib import Path
from tempfile import TemporaryDirectory

from cases import CASES, HERE, ROOT, build, require

LOCK = Path.home() / "justrust-clean-room/experiments/gpu/run"
MASK = (1 << 32) - 1


def command(files):
    node = Path("/dev/dri/renderD128")
    sysfs = Path("/sys/class/drm/renderD128").resolve(strict=True)
    pci = (sysfs / "device").resolve(strict=True)
    require(
        node.is_char_device()
        and node.stat().st_rdev == os.makedev(226, 128)
        and (pci / "vendor").read_text().strip() == "0x8086",
        "expected Intel renderD128",
    )
    icd = "/etc/OpenCL/vendors/intel.icd"
    # Same lock and namespace limits as the Warp lab. The worker sees only
    # runtime dependencies, the render node and fixed read-only fixtures.
    cmd = [
        "/usr/bin/timeout",
        "-k",
        "1s",
        "45s",
        "/usr/bin/prlimit",
        "--cpu=25",
        "--as=4294967296",
        "--core=0",
        "--nofile=128",
        "--fsize=1048576",
        "--",
        "/usr/bin/bwrap",
        "--die-with-parent",
        "--new-session",
        "--unshare-all",
        "--unshare-user",
        "--disable-userns",
        "--cap-drop",
        "ALL",
        "--clearenv",
    ]
    for key, value in [
        ("HOME", "/tmp"),
        ("XDG_RUNTIME_DIR", "/tmp"),
        ("OPENBLAS_NUM_THREADS", "1"),
        ("PYOPENCL_NO_CACHE", "1"),
        ("NEO_CACHE_PERSISTENT", "0"),
        ("PYOPENCL_COMPILER_OUTPUT", "1"),
    ]:
        cmd += ["--setenv", key, value]
    for src, dst in [
        (sys.base_prefix, "/python"),
        (sysconfig.get_path("purelib"), "/packages"),
        ("/usr/lib", "/usr/lib"),
        (icd, icd),
        (pci, pci),
        (files, "/fixtures"),
        (HERE / "render.py", "/render.py"),
    ]:
        cmd += ["--ro-bind", src, dst]
    return [
        *cmd,
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib",
        "/lib64",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--dev-bind",
        node,
        node,
        "--dir",
        (pci / "driver").resolve(strict=True),
        "--symlink",
        sysfs,
        "/sys/class/drm/renderD128",
        "--symlink",
        sysfs,
        "/sys/dev/char/226:128",
        "--symlink",
        pci,
        "/sys/bus/pci/devices/" + pci.name,
        "--symlink",
        "../renderD128",
        f"/dev/dri/by-path/pci-{pci.name}-render",
        "--size",
        "33554432",
        "--perms",
        "0700",
        "--tmpfs",
        "/tmp",
        "--chdir",
        "/tmp",
        "--remount-ro",
        "/",
        "--",
        "/python/bin/python3.12",
        "-I",
        "-B",
        "/render.py",
    ]


def subgroup_check(block):
    # Validate each advertised subgroup as a set. Subgroup lane is not
    # inferred from local id, and the final subgroup need not be full.
    groups = {}
    for x in block:
        require(x >> 30 == 1, "subgroup reduce(1) disagrees with actual width")
        next_lane, lane, size, index, count = [(x >> n) & 63 for n in range(0, 30, 6)]
        size += 1
        require(next_lane == (lane + 1) % size and index <= count, "bad subgroup shuffle")
        groups.setdefault(index, []).append((lane, size, count + 1))
    require(sorted(groups) == list(range(len(groups))), "bad subgroup IDs")
    for members in groups.values():
        require(
            sorted(members) == [(i, len(members), len(groups)) for i in range(len(members))],
            "bad subgroup membership or count",
        )
    return sorted(map(len, groups.values()))


def verify(data, result):
    require(set(result["cases"]) == set(CASES), "incomplete results")
    print(result["gpu"], result["driver"])
    for name, (width, groups, digest) in CASES.items():
        record = result["cases"][name]
        n = width * groups
        out = record["output"][:n]
        expected = 11 + n if name == "GpuTickets" else 3 if name == "Atomics" else 11
        require(record["source"] == digest and record["event_ns"] > 0, name)
        require(record["cell"] == [expected] + [0xABABABAB] * 16, name + " device word or guard")
        require(record["output"][n:] == [0xA5A5A5A5] * 16, name + " output guard")
        if name == "GpuTickets":
            require(
                sorted(x >> 6 for x in out) == list(range(11, 11 + n)), "device ticket permutation"
            )
        sizes = []
        for start in range(0, n, width):
            block = out[start : start + width]
            values = data[start : start + width]
            if name == "GpuExample":
                total = sum(values)
                answer = [
                    (values[((lane + 33) % width) ^ 1] + total) & MASK for lane in range(width)
                ]
            elif name == "GpuTickets":
                require(
                    sorted(x & 63 for x in block) == list(range(width)), "group ticket permutation"
                )
                continue
            elif name == "Subgroups":
                sizes.append(subgroup_check(block))
                continue
            elif name == "Tiles":
                # Four reversals cancel, leaving the original word plus local ID.
                answer = [(x + i) & MASK for i, x in enumerate(values)]
            elif name == "Atomics":
                answer = [0o1123332114]  # ten observations, three bits per value
            elif name == "Extrema":
                answer = [(((min(values) + max(values)) & MASK) >> 1) ^ min(values)] * width
            else:
                raise ValueError(name)
            require(block == answer, (name, start, block[:4], answer[:4]))
        print(
            f"PASS {name} {groups}x{width}, local={record['local_bytes']} bytes",
            f"subgroups={sizes}" if sizes else "",
        )


def main(host):
    scratch = Path(os.environ["JCODE_SCRATCH_DIR"])
    require(scratch.is_absolute() and scratch.is_dir(), "use private scratch")
    with TemporaryDirectory(dir=scratch) as tmp:
        work = Path(tmp)
        files = build(work, host)
        count = max(w * g for w, g, _ in CASES.values())
        data = [(0xFFFFFFFE + 17 * i) & MASK for i in range(count)]
        (files / "input.bin").write_bytes(struct.pack(f"<{count}I", *data))
        (files / "jobs.json").write_text(json.dumps(CASES))
        cmd = command(files)
        with (work / "reply").open("x+b") as output:
            with LOCK.open("rb") as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    sys.exit(75)
                subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=output, timeout=50, check=True)
            output.seek(0)
            verify(data, json.load(output))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ROOT / "form")
