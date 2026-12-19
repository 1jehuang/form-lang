#!/usr/bin/env python3
"""Build a development object and example CLI. Only form_vertical is certified."""

import argparse
import re
import shutil
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/levenshtein"
SPEC = "x86-64-sysv/levenshtein-vertical/avx2-v1"


def check_symbol(path, expected):
    # GNU objdump limits --disassemble= to the function's declared size. Check
    # both the object and final ELF, not just the file handed to the assembler.
    dump = sp.check_output(
        ["objdump", "-w", "--disassemble=form_vertical", path], text=True
    )
    rows = re.findall(r"^\s*[0-9a-f]+:\s*((?:[0-9a-f]{2} )+)", dump, re.M)
    if bytes.fromhex("".join(rows)) != expected:
        raise ValueError(f"form_vertical bytes differ in {path.name}")


def assemble(stage):
    # The architecture law proves layout only. Publication must independently
    # certify the actual instruction bytes, including the store destination.
    pin = (SOURCE / "Vertical.pin").read_text().strip()
    if not re.fullmatch(r"2:[0-9a-f]{64} Vertical", pin):
        raise ValueError("invalid vertical architecture pin")
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        work = Path(tmp)
        for name in ("Vertical.form", "VerticalBounds.form"):
            shutil.copyfile(SOURCE / name, work / name)
        sp.run([ROOT / "form", "--assembly", "--architecture", pin,
                "Vertical.form", "vertical.s"], cwd=work, check=True)
        # Export the checked leaf without emitting any additional instructions.
        with (work / "vertical.s").open("a") as asm:
            asm.write("""
.globl form_vertical
.set form_vertical, fk_1_vertical
.type form_vertical, @function
.size form_vertical, . - form_vertical
.section .note.GNU-stack,"",@progbits
""")
        sp.run(["as", "--64", "-o", stage / "vertical.o", "vertical.s"],
               cwd=work, check=True)
    sp.run(["objcopy", "-O", "binary", "-j", ".text", "vertical.o", "vertical.bin"],
           cwd=stage, check=True)


def build(stage):
    raw = stage / "vertical.bin"
    obj = stage / "vertical.o"
    cli = stage / "distance"
    assemble(stage)
    expected = raw.read_bytes()
    if not expected:
        raise ValueError("empty vertical image")
    check_symbol(obj, expected)
    sp.run(["gcc", "-O2", "-mavx2", "-Wall", "-Wextra", "-Werror",
            "examples/levenshtein/distance.c", obj, "-o", cli], cwd=ROOT, check=True)
    check_symbol(cli, expected)
    bundle = stage / "vertical.zip"
    sp.run(["./form", "--publish", raw, bundle, "--spec", SPEC,
            "--certificate", "ReleaseVertical.verticalLiteral"], cwd=ROOT, check=True)
    if not bundle.stat().st_size or raw.read_bytes() != expected:
        raise ValueError("missing certificate or changed vertical image")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for vertical.bin, vertical.o, vertical.zip and distance")
    args = parser.parse_args()
    output = args.output.absolute()
    if output.exists() or output.is_symlink():
        parser.error(f"output already exists: {output}")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        stage = Path(tmp) / "build"
        stage.mkdir(mode=0o700)
        build(stage)
        stage.rename(output)
    print(f"Verified form_vertical in {output}/vertical.o and {output}/distance (development build)")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, sp.CalledProcessError) as error:
        sys.exit(f"build refused: {error}")
