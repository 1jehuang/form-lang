"""Fixed device fixtures only. No caller-provided shaders or kernel arguments."""

import re
import shutil
import subprocess
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB = ROOT / "FormLang"
# (workgroup width, groups, reviewed OpenCL source SHA-256). These bind
# the lab's buffer extents and entry point to the exact Form build output.
CASES = {
    "GpuExample": (64, 5, "fd3d0d9efaf4813ca3c56925392ffbab6535e64500bc33c61f83015f0a9becbf"),
    "GpuTickets": (64, 5, "a8dbb11ef97ac09d065c0081e23e344e52bd3df8093fc5bf75a79fcdb3d08ef1"),
    "Subgroups": (64, 5, "367c7031f185c2eda52ab05e0921a9f201233f449fd7229aab020b3352a8d3a0"),
    "Atomics": (1, 1, "8ce9fbdd22910ecf4c7526da8f9d574d22c2ef43ae9ef82ae735b95459549990"),
    "Tiles": (256, 3, "bc2be847b0592696108f1d886d0b35f7d3b1e6e324d18739f7eea7e041d36a0e"),
    "Extrema": (2, 4, "d89436a41c79c3bcec992716fb7129456a38126bdf16cb9308345ca27ba976bf"),
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def invoke(host, cwd, *args, error=None):
    p = subprocess.run([host, *args], env={}, cwd=cwd, capture_output=True, check=False, timeout=90)
    if error is None:
        require(p.returncode == 0 and not p.stderr, (args, p.stderr[:500]))
    else:
        require(
            p.returncode == 1 and error in p.stderr and not p.stdout,
            (args, p.returncode, p.stdout[-150:], p.stderr[:500]),
        )
    return p.stdout


def sources(dest, name="Gpu"):
    target = dest / (name + ".form")
    if target.exists():
        return
    shutil.copyfile(LIB / target.name, target)
    for dep in re.findall(r"^import ([A-Za-z0-9_]+)$", target.read_text(), re.MULTILINE):
        sources(dest, dep)


def build(work, host):
    shaders = work / "shaders"
    shaders.mkdir()
    sources(work)
    for name, (width, _, digest) in CASES.items():
        src = name + ".form"
        shutil.copyfile((LIB if name.startswith("Gpu") else HERE) / src, work / src)
        target = shaders / (name + ".cl")
        report = invoke(host, work, "--kind", "opencl", src, target)
        text = target.read_bytes()
        require(f"({len(text)} opencl bytes)\n".encode() in report, report)
        require(
            sha256(text).hexdigest() == digest and f"#define W {width}\n".encode() in text,
            ("unreviewed output", name, sha256(text).hexdigest()),
        )
    return shaders
