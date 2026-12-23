#!/usr/bin/env python3
"""Check production Fn contracts and actual inline fragments, without executing x86."""

import os
import re
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
POLICY = "FormLang.Levenshtein.VerticalRelease"
SURFACES = {"native": "", "sys_simd": "sys_", "asm_simd": "asm_"}
DESTINATIONS = [(0, 1), (9, 10), (11, 12), (7, 8)]


def run(*args):
    return sp.check_output(args, cwd=ROOT, text=True)


def fragments(directory, surface, prefix):
    obj = directory / f"{surface}.o"
    run("as", "--64", directory / f"{surface}.s", "-o", obj)
    # Use disassembly boundaries rather than arbitrary substring matches.
    lines = run("objdump", "-d", "-M", "intel", "--insn-width=16", obj)
    loops = {}
    current = None
    for line in lines.splitlines():
        if label := re.fullmatch(r"[0-9a-f]+ <(\w+)>:", line):
            current = label[1]
            loops[current] = []
        elif current and (
            ins := re.fullmatch(r"\s*[0-9a-f]+:\s+((?:[0-9a-f]{2} )+)\s*(.+)", line)
        ):
            loops[current].append((bytes.fromhex(ins[1]), ins[2].strip()))
    found = []
    stages = ["first_last", "first", "next", "next_last", "short32", "short16"]
    for family, width in [
        ("lev", 1),
        ("pair", 2),
        ("triple", 3),
        ("quad", 4),
        ("windows", 3),
    ]:
        for stage in stages[: 4 if family == "windows" else 6]:
            label = f"{prefix}{family}_{stage}_loop"
            body = loops[label]
            for stream, (p, m) in enumerate(DESTINATIONS[:width]):
                ops = [
                    f"vpandn ymm{m},ymm6,ymm3",
                    f"vpandn ymm{p},ymm5,ymm3",
                    f"vpandn ymm{p},ymm{p},ymm6",
                ]
                matches = [
                    b"".join(raw for raw, _ in body[i : i + 3])
                    for i in range(len(body))
                    if [op for _, op in body[i : i + 3]] == ops
                ]
                if len(matches) != 1:
                    raise ValueError(
                        f"{label}: expected one vertical update for stream {stream}"
                    )
                found.append((stream, matches[0]))
    return found


def check(directory, stream, data, accepted=True):
    path = directory / "inline.bin"
    path.write_bytes(data)
    tag = str(stream) if stream else ""
    proc = sp.run(
        [
            sys.executable,
            ROOT / "scripts/check-runtime-release.py",
            path,
            "--policy",
            POLICY + ".policy" + tag,
            "--certificate",
            POLICY + ".certificate" + tag,
        ],
        cwd=ROOT,
        text=True,
        check=False,
        capture_output=True,
        timeout=210,
    )
    if accepted:
        if proc.returncode or "diagnostic only, not a release: sha256=" not in proc.stdout:
            raise ValueError(proc.stdout + proc.stderr)
        print(proc.stdout.splitlines()[-1])
    elif not proc.returncode or "Type mismatch" not in proc.stdout + proc.stderr:
        raise ValueError(
            "expected certificate type mismatch: " + proc.stdout + proc.stderr
        )


def main():
    run("lake", "build", "FormLang.Levenshtein", "FormLang.Experiments.MyersFused")
    run("lake", "env", "lean", "--run", "scripts/LevenshteinSmoke.lean")
    with tempfile.TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        directory = Path(tmp)
        run(
            "lake",
            "env",
            "lean",
            "--run",
            "experiments/levenshtein/Emit.lean",
            directory,
        )
        blocks = {}
        count = 0
        for surface, prefix in SURFACES.items():
            for stream, data in fragments(directory, surface, prefix):
                if blocks.setdefault(stream, data) != data:
                    raise ValueError(f"inconsistent bytes at {surface} stream {stream}")
                count += 1
        if count != 216 or set(blocks) != set(range(4)):
            raise ValueError("incomplete stream inventory")
        for stream, data in blocks.items():
            check(directory, stream, data)
        original = blocks[0]
        # Wrong output placement, truncation, extra bytes, illegal memory form,
        # and a different valid logical opcode all fail the named proof.
        for bad in [
            blocks[1],
            original[:-1],
            original + b"\x90",
            original[:3] + b"\x0b" + original[4:],
            original[:2] + b"\xdb" + original[3:],
        ]:
            check(directory, 0, bad, False)
        print(
            f"{count} inline sites checked across three emitters; five negative controls refused."
        )


if __name__ == "__main__":
    main()
