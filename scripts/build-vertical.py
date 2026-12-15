#!/usr/bin/env python3
"""Build a development object and example CLI. Only form_vertical is certified."""

import argparse
import re
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULE = "FormLang.Levenshtein.VerticalCall"


def check_symbol(path, expected):
    # GNU objdump limits --disassemble= to the function's declared size. Check
    # both the object and final ELF, not just the file handed to the assembler.
    dump = sp.check_output(
        ["objdump", "-w", "--disassemble=form_vertical", path], text=True
    )
    rows = re.findall(r"^\s*[0-9a-f]+:\s*((?:[0-9a-f]{2} )+)", dump, re.M)
    if bytes.fromhex("".join(rows)) != expected:
        raise ValueError(f"form_vertical bytes differ in {path.name}")


def build(stage):
    raw = stage / "vertical.bin"
    obj = stage / "vertical.o"
    cli = stage / "distance"
    sp.run(["lake", "build", "FormLang.Levenshtein"], cwd=ROOT, check=True)
    sp.run(["lake", "env", "lean", "--run", "scripts/EmitVertical.lean", raw],
           cwd=ROOT, check=True)
    sp.run([sys.executable, "scripts/check-runtime-release.py", raw,
            "--policy", MODULE + ".policy", "--certificate", MODULE + ".certificate"],
           cwd=ROOT, check=True)
    expected = raw.read_bytes()
    # No second implementation or handwritten byte literal. The only code in
    # this object is the leaf emitted by the audited Runtime.Program above.
    sp.run(["as", "--64", "-o", obj], cwd=stage, text=True, check=True, input='''
.text
.globl form_vertical
.type form_vertical, @function
form_vertical:
.incbin "vertical.bin"
.size form_vertical, . - form_vertical
.section .note.GNU-stack,"",@progbits
''')
    check_symbol(obj, expected)
    sp.run(["gcc", "-O2", "-mavx2", "-Wall", "-Wextra", "-Werror",
            "examples/levenshtein/distance.c", obj, "-o", cli], cwd=ROOT, check=True)
    check_symbol(cli, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for vertical.bin, vertical.o and distance")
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
