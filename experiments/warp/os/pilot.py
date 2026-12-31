# /// script
# requires-python = "==3.12.*"
# dependencies = ["numpy==2.5.5", "pyopencl==2026.1.5"]
# ///
"""Prepare authenticated public test inputs. Only the inner jail has a GPU."""

import argparse
import fcntl
import os
import subprocess as sp
import sys
import sysconfig
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import entry
import image

HERE = Path(__file__).resolve().parent
GPU = Path.home() / "justrust-clean-room/experiments/gpu"
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(GPU / "warp"))
import launch


def handoff(work):
    # launch.transition confines the Form checker, includes all imported
    # sources in its cache key and requires these exact two output records.
    path = work / "handoff"
    path.mkdir()
    body = launch.transition(
        path,
        "Handoff",
        2,
        [(0, 1), (1, 0)],
        ("surplus = observed - required", "surplus = required - observed"),
        sha256((image.ROOT / "form").read_bytes()).digest(),
    )
    return (
        "static inline uint2 handoff(uint r0, uint r1) {\n" + body + "\nreturn (uint2)(r2,r3);\n}\n"
    )


def prepare(work, data):
    public = work / "guest"
    public.mkdir()
    limits = image.build(data, public)
    # Only checked arithmetic and fixed programs enter the OpenCL source.
    code = (public / "limits.h").read_text() + entry.HEADER + handoff(work)
    for name in ("memory.cl", "platform.cl", "run.cl", "handoff.cl"):
        code += (HERE / name).read_text()
    (public / "machine.cl").write_text(code)
    print(
        f"{limits['U_OFFSET']} supervisor and {limits['SITE_COUNT'] - limits['U_OFFSET']} "
        f"FIP sites, {image.RAM >> 20} MiB guest RAM",
        file=sys.stderr,
    )
    return public


def command(public, header, mode, width):
    # Same confinement as the Just Rust Warp lab. No host home, other device
    # nodes, network, compiler checkout, host caches, or executable input.
    node = Path("/dev/dri/renderD128")
    sysfs = Path("/sys/class/drm/renderD128").resolve(strict=True)
    pci = (sysfs / "device").resolve(strict=True)
    if (
        not node.is_char_device()
        or node.stat().st_rdev != os.makedev(226, 128)
        or (pci / "vendor").read_text().strip() != "0x8086"
    ):
        raise ValueError("expected Intel renderD128")
    icd = "/etc/OpenCL/vendors/intel.icd"
    cmd = [
        "/usr/bin/timeout",
        "-k",
        "1s",
        "45s",
        "/usr/bin/prlimit",
        "--cpu=25",
        "--core=0",
        "--as=4294967296",
        "--nofile=128",
        "--fsize=1073741824",
        "--",
    ] + launch.JAIL
    for key, value in [
        ("HOME", "/tmp"),
        ("XDG_RUNTIME_DIR", "/tmp"),
        ("OPENBLAS_NUM_THREADS", "1"),
        ("PYOPENCL_NO_CACHE", "1"),
        ("NEO_CACHE_PERSISTENT", "0"),
    ]:
        cmd += ["--setenv", key, value]
    for src, dest in [
        (sys.base_prefix, "/python"),
        (sysconfig.get_path("purelib"), "/packages"),
        ("/usr/lib", "/usr/lib"),
        (icd, icd),
        (pci, pci),
        (header, "/slice.h"),
        (GPU / "target/release/jr-gpu", "/jr-gpu"),
        (GPU / "warp", "/lab"),
        (GPU / "examples/palette.rs", "/palette.rs"),
        (public, "/guest"),
        *[
            (HERE / name, "/opt/warp/os/" + name)
            for name in (
                "device.py",
                "entry.py",
                "image.py",
                "timing.py",
                "compare.py",
                "pairs.py",
            )
        ],
    ]:
        cmd += ["--ro-bind", src, dest]
    cmd += [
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
        "/opt/warp/os/device.py",
        mode,
        str(width),
    ]
    return cmd


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "mode",
        choices=(
            "warp-verify",
            "warp-bench",
            "warp-restore",
            "warp-cohort",
            "warp-batch",
            "warp-pairs",
            "smoke",
            "cubin",
        ),
    )
    ap.add_argument("width", nargs="?", type=int, default=1025)
    ap.add_argument("--images", type=Path, default=image.ROOT / ".lake/serverless")
    args = ap.parse_args()
    if not 1 <= args.width <= 262144:
        ap.error("invalid table size")
    if launch.FORM.resolve() != image.ROOT:
        ap.error("the compiler and OS must use the same Form checkout")
    if args.mode == "warp-pairs" and args.images != image.ROOT / ".lake/serverless":
        ap.error("KVM requires the checkout's own trusted publisher")
    with TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        work = Path(tmp)
        header = launch.slice_rows(work)
        data = image.snapshot(args.images)
        public = prepare(work, data)
        if args.mode == "warp-verify":
            (public / "test_frames.cl").write_bytes((HERE / "test_frames.cl").read_bytes())
        if args.mode == "cubin":
            import cubins

            cubins.check((public / "machine.cl").read_text(), GPU / "warp", header)
            return 0
        with (GPU / "run").open() as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return 75
            # Keep the original lab resource ceilings per isolated run.
            # Only the pairs benchmark connects a separate KVM process to
            # the device lab. Neither device node is shared with the other.
            if args.mode == "warp-pairs":
                import pairs

                pairs.run(command(public, header, args.mode, 0), GPU, work, data)
                return 0
            if args.mode == "warp-verify":
                jobs = [
                    (mode, args.width)
                    for mode in (
                        "verify-guests",
                        "verify-handoff",
                        "verify-compiler",
                        "verify-capacity",
                    )
                ]
            elif args.mode in ("warp-bench", "warp-restore", "warp-cohort"):
                jobs = [(args.mode, count) for count in (1, 256, 1024)]
            else:
                jobs = [(args.mode, args.width)]
            for mode, value in jobs:
                status = sp.run(
                    command(public, header, mode, value), timeout=50, check=False
                ).returncode
                if status:
                    print(f"{mode} failed ({status})", file=sys.stderr)
                    return status
            return 0


if __name__ == "__main__":
    sys.exit(main())
