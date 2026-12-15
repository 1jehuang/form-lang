#!/usr/bin/env python3
"""Compare the AVX2 leaf decoder with GNU objdump. No candidate code is executed."""

import os
import re
import subprocess as sp
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def probe(path):
    sp.run(["lake", "build", "FormLang.Hardware.Avx2Leaf"], cwd=ROOT, check=True)
    sp.run(["lake", "env", "lean", "--run", "scripts/levenshtein/VerticalDecode.lean", path],
           cwd=ROOT, check=True)
    forms = []
    for line in path.read_text().splitlines():
        raw, instruction = line.split("\t")
        forms.append((bytes(map(int, raw.split(","))), instruction))

    # VEX2: 16 x 16 x 8 operands. VEX3: 16³ operands and four ignored X/W choices.
    counts = {(4, "vmovdqu"): 16, (1, "ret"): 1}
    for name in ("vpand", "vpandn", "vpor", "vpxor"):
        counts[4, name] = 16 * 16 * 8
        counts[5, name] = 16**3 * 4
    actual = Counter((len(raw), instruction.split()[0]) for raw, instruction in forms)
    if actual != counts or len({raw for raw, _ in forms}) != 73_745:
        raise AssertionError(f"expected 73745 distinct encodings, got {actual}")
    return forms


def disassemble(path):
    text = sp.check_output(
        ["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", path], text=True
    )
    for line in text.splitlines():
        if re.match(r"^\s*[0-9a-f]+:", line):
            _, raw, instruction = line.split("\t")
            yield bytes.fromhex(raw), " ".join(instruction.split())


def main():
    with tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        work = Path(tmp).resolve()
        forms = probe(work / "rows.tsv")
        binary = work / "forms.bin"
        binary.write_bytes(b"".join(raw for raw, _ in forms))
        for expected, observed in zip(forms, disassemble(binary), strict=True):
            if expected != observed:
                raise AssertionError(f"Lean {expected!r} != objdump {observed!r}")
        print(f"{len(forms)} encodings matched GNU objdump (73728 logic, 16 stores, 1 RET)")


if __name__ == "__main__":
    main()
