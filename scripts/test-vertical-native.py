#!/usr/bin/env python3
"""Run the public AVX2 build, check its SysV leaf, and compare the CLI to scalar DP."""

import os
import platform
import random
import shutil
import subprocess as sp
import sys
import tempfile
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]


def distance(a, b):
    row = list(range(len(a) + 1))
    for j, y in enumerate(b, 1):
        new = [j]
        for i, x in enumerate(a, 1):
            new.append(min(row[i] + 1, new[-1] + 1, row[i - 1] + (x != y)))
        row = new
    return row[-1]


def pairs():
    yield b"", b""
    yield b"", b"abc"
    yield b"kitten", b"sitting"
    yield b"\xc3\xa9", b"e"
    yield b"\x80\xff", b"\xff\x80"
    yield b"a" * 63, b"a" * 64
    yield b"a" * 64, b"a" * 64
    yield b"a" * 64, b"b" * 64
    yield b"ab" * 32, b"ba" * 32 + b"a"
    yield b"xyz", b"xy" * 4096
    rng = random.Random(2026)
    for m in range(65):
        for alphabet in (b"ACGT", bytes(range(1, 256))):
            n = rng.randint(m, 200)
            yield bytes(rng.choices(alphabet, k=m)), bytes(rng.choices(alphabet, k=n))


def check_cli(binary):
    count = 0
    for a, b in pairs():
        expected = f"{distance(a, b)}\n".encode()
        for args in ((a, b), (b, a)):
            result = sp.run([binary, *args], capture_output=True, timeout=5)
            if result.returncode or result.stdout != expected or result.stderr:
                raise AssertionError((result, expected))
            count += 1
    invalid = [(), (b"a",), (b"a", b"b", b"c"), (b"a" * 65, b"b" * 65)]
    for args in invalid:
        result = sp.run([binary, *args], capture_output=True, timeout=5)
        if result.returncode != 2 or result.stdout or not result.stderr:
            raise AssertionError(result)
    print(f"{count} distances matched scalar DP, {len(invalid)} invalid calls rejected")


def check_release(work, out):
    # Use the real builder, not a test invocation of --publish. A fresh layout
    # pin can authorize assembly, but it cannot authorize another store address.
    repo = work / "mutant"
    with ZipFile(out / "vertical.zip") as bundle:
        if bundle.read("artifact.bin") != (out / "vertical.bin").read_bytes():
            raise AssertionError("certificate does not contain the assembled leaf")
        bundle.extractall(repo)
    shutil.copy2(ROOT / "form", repo / "form")
    (repo / "scripts").mkdir()
    shutil.copyfile(ROOT / "scripts/build-vertical.py", repo / "scripts/build-vertical.py")
    example = Path("examples/levenshtein")
    src = shutil.copytree(ROOT / example, repo / example)
    source, bounds = src / "Vertical.form", src / "VerticalBounds.form"

    def digest(data):
        return sha256(b"Vertical\0" + data + b"\0").hexdigest()

    old = source.read_bytes()
    new = old.replace(b"(%rdi)", b"(%rsi)", 1)
    if old == new or bounds.read_text().count(digest(old)) != 1:
        raise AssertionError("missing production store or architecture pin")
    source.write_bytes(new)
    bounds.write_text(bounds.read_text().replace(digest(old), digest(new)))
    (src / "Vertical.pin").write_text(f"2:{sha256(bounds.read_bytes()).hexdigest()} Vertical\n")
    rejected = work / "rejected"
    result = sp.run([sys.executable, "scripts/build-vertical.py", rejected], cwd=repo,
                    capture_output=True, timeout=120)
    if (result.returncode != 1 or b"release refused: unregistered certificate" not in result.stderr
            or os.path.lexists(rejected)):
        raise AssertionError((result, rejected))
    print("Certified leaf matched; re-pinned RSI store refused before exposing the build")


def main():
    cpuinfo = Path("/proc/cpuinfo")
    if (
        platform.machine() != "x86_64"
        or not cpuinfo.is_file()
        or "avx2" not in cpuinfo.read_text().split()
    ):
        sys.exit("native vertical tests require an x86-64 Linux host with AVX2")
    with tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        work = Path(tmp).resolve()
        out, checker = work / "build", work / "vertical-test"
        sp.run([sys.executable, "scripts/build-vertical.py", out], cwd=ROOT, check=True)
        check_release(work, out)
        flags = ["-O2", "-mavx2", "-Wall", "-Wextra", "-Werror", "-Iexamples/levenshtein"]
        sources = [
            "scripts/levenshtein/vertical-test.c",
            "scripts/levenshtein/vertical-probe.S",
        ]
        sp.run(
            ["gcc", *flags, *sources, out / "vertical.o", "-o", checker],
            cwd=ROOT,
            check=True,
        )
        sp.run([checker], check=True, timeout=10)
        check_cli(out / "distance")


if __name__ == "__main__":
    main()
