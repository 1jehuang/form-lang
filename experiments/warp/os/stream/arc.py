# /// script
# requires-python = "==3.12.*"
# dependencies = ["numpy==2.5.5", "pyopencl==2026.1.5"]
# ///
"""Fixed public experiments only. No executable or kernel path from the caller."""

import argparse
import fcntl
import os
import shutil
import subprocess as sp
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from target import HERE, image, pilot, proof, require, source


def compile_image(work, guest):
    # ocloc is a trusted offline build tool, not a render client. No GPU,
    # launcher, user request, source tree, external binary or home in this jail.
    out = work / "code"
    out.mkdir()
    cmd = [
        "/usr/bin/timeout",
        "-k",
        "2s",
        "120s",
        "/usr/bin/prlimit",
        "--cpu=100",
        "--core=0",
        "--nofile=128",
        "--as=4294967296",
        "--fsize=67108864",
        "--",
        "/usr/bin/nice",
        "-n",
        "15",
        *pilot.launch.JAIL,
        "--setenv",
        "HOME",
        "/tmp",
        "--ro-bind",
        "/usr/lib",
        "/usr/lib",
        "--symlink",
        "usr/lib",
        "/lib",
        "--ro-bind",
        "/lib64",
        "/lib64",
        "--ro-bind",
        "/usr/bin/ocloc",
        "/bin/ocloc",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--size",
        "67108864",
        "--tmpfs",
        "/tmp",
        "--ro-bind",
        guest / "native.cl",
        "/image.cl",
        "--bind",
        out,
        "/out",
        "--chdir",
        "/out",
        "--remount-ro",
        "/",
        "--",
        "/bin/ocloc",
        "compile",
        "-device",
        "30.0.4",
        "-exclude_ir",
        "-file",
        "/image.cl",
        "-output_no_suffix",
        "-output",
        "resident",
        "-options",
        "-cl-std=CL1.2",
    ]
    start = monotonic()
    sp.run(cmd, stdin=sp.DEVNULL, stdout=sys.stderr, timeout=125, check=True)
    binary = out / "resident.bin"
    require(
        not binary.is_symlink()
        and binary.is_file()
        and 0 < binary.stat().st_size < 64 << 20,
        "invalid ocloc result",
    )
    blob = binary.read_bytes()
    require(
        blob.startswith(b"\x7fELF")
        and b".text.serve\0" in blob
        and b".spv\0" not in blob,
        "expected native Intel executable, not intermediate code",
    )
    (guest / "resident.bin").write_bytes(blob)
    print(
        f"AOT {monotonic() - start:.3f}s, {len(blob)} bytes, sha256={image.digest(blob)}",
        file=sys.stderr,
        flush=True,
    )


def run(work, mode, *, data=None, jobs=1):
    guest = work / "guest"
    if mode == "differential":
        control = work / "control"
        control.mkdir()
        other = pilot.prepare(control, data)
        for name in ("init", "ram"):
            require(
                (other / name).read_bytes() == (guest / name).read_bytes(),
                "different guest images",
            )
        shutil.copyfile(guest / "resident.bin", other / "resident.bin")
        guest = other
    for worker in ("worker.py", "group.py"):
        shutil.copyfile(HERE / worker, guest / worker)
    cmd = pilot.command(guest, work / "slice.h", mode, jobs)
    require(cmd[-3] == "/opt/warp/os/device.py", "unexpected pilot jail")
    cmd[-3] = "/guest/worker.py"
    with (pilot.GPU / "run").open() as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit(75)
        if mode in ("bench", "cohort"):
            import group

            slots = 4 if mode == "cohort" else 1
            group.run(cmd, pilot.GPU, work / f"kvm-{jobs}-{slots}", data, jobs, slots)
        else:
            sp.run(cmd, stdin=sp.DEVNULL, timeout=50, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["check", "bench", "all"])
    args = parser.parse_args()
    pci = Path("/sys/class/drm/renderD128/device")
    require(
        (pci / "device").read_text().strip() == "0xb080"
        and (pci / "revision").read_text().strip() == "0x04",
        "unsupported Arc stepping",
    )
    require(pilot.launch.FORM.resolve() == image.ROOT, "mismatched Form checkout")
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        work = Path(tmp)
        header = pilot.launch.slice_rows(work)
        data = image.snapshot(image.ROOT / ".lake/serverless")
        proof(work / "proof")
        guest = work / "guest"
        guest.mkdir()
        counts = source(data, guest, header)
        print(
            "checked procedures/rows",
            counts,
            "source",
            image.digest((guest / "native.cl").read_bytes()),
            file=sys.stderr,
            flush=True,
        )
        compile_image(work, guest)
        # Each run retains the ordinary 25 CPU second, 45 wall second and
        # 4 GiB address space limits. No state crosses a device jail.
        if args.mode in ("check", "all"):
            run(work, "check")
            run(work, "differential", data=data)
            run(work, "peers")
        if args.mode in ("bench", "all"):
            for jobs in (1, 256, 1024):
                for mode in ("bench", "cohort"):
                    run(work, mode, data=data, jobs=jobs)


if __name__ == "__main__":
    main()
