"""Generate the two native pilot inputs from this checkout's checked Form builds."""

import shutil
import struct
import subprocess as sp
from hashlib import sha256
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / "form"
FIP = ROOT / "scripts/kernel/fip"
MAPS = ("upper", "lower", "rot13", "mask")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def grant(work):
    # Form resolves imports only among regular siblings. Keep its exact library
    # prefix, without editing FormLang/ or leaving any generated files there.
    src = work / "Grant.form"
    shutil.copyfile(HERE / src.name, src)
    queue = [src]
    for path in queue:
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                name = line.split()[1] + ".form"
                dest = work / name
                if not dest.exists():
                    shutil.copyfile(ROOT / "FormLang" / name, dest)
                    queue.append(dest)
    rows = work / "grant.bin"
    sp.run([FORM, "--kind", "form", src, rows], stdout=sp.DEVNULL, check=True)
    # Replacing the grant with a second copy of excess must break grantCorrect.
    bad = work / "BadGrant.form"
    bad.write_text(
        src.read_text().replace(
            "granted = remaining - excess", "granted = remaining - allowance"
        )
    )
    check = sp.run([FORM, "--check", bad], check=False, capture_output=True)
    if (
        check.returncode != 1
        or b"grantCorrect failed type checking" not in check.stderr
    ):
        raise ValueError("Form did not reject a changed grant for the expected reason")

    # Tiny experimental lowering. The emitted records, not the source text,
    # select both native operands. Reject anything other than straight-line
    # saturating subtraction with fresh destinations and initialized inputs.
    code = ["static inline ulong grant(ulong r0, ulong r1) {"]
    registers = {0, 1}
    for op, dst, a, b in struct.iter_unpack("<4Q", rows.read_bytes()):
        if op != 2 or dst != len(registers) or a not in registers or b not in registers:
            raise ValueError("unexpected grant row")
        code.append(f"  ulong r{dst} = r{a} > r{b} ? r{a} - r{b} : 0;")
        registers.add(dst)
    if len(registers) != 4:
        raise ValueError("wrong grant ABI")
    return "\n".join(code + ["  return r3;", "}"])


def transitions(binary):
    """Observe the real FIP service. State 0..9 is its digit, 10..13 are maps."""

    def run(data, *args):
        return sp.check_output([binary, *args], input=data, timeout=20)

    # For every pre-state and possible byte: set digit, consume byte, read digit.
    probes = b"".join(bytes((48 + d, b, 63)) for d in range(10) for b in range(256))
    replies = run(probes, "call", "counter")
    table = np.empty((14, 256), np.uint16)
    for i in range(2560):
        start, emitted, after = replies[3 * i : 3 * i + 3]
        d, b = divmod(i, 256)
        if start != 48 + d or not 48 <= after <= 57:
            raise ValueError("unexpected FIP counter state")
        table[d, b] = ((after - 48) << 8) | emitted
    for state, name in enumerate(MAPS, 10):
        output = run(bytes(range(256)), name)
        table[state] = np.frombuffer(output, dtype=np.uint8).astype(np.uint16) | (
            state << 8
        )
    return table


def build(work):
    if digest(FORM) != (ROOT / "bootstrap/form.sha256").read_text().split()[0]:
        raise ValueError("compiler does not match bootstrap/form.sha256")
    body = grant(work)
    binary = work / "form-fip"
    sp.run(["bash", FIP / "build.sh", work], check=True, stdout=sp.DEVNULL)
    table = transitions(binary)
    source = (HERE / "pilot.h").read_text().replace("/* FORM_GRANT */", body)
    lib = work / "pilot.so"
    sp.run(
        [
            "gcc",
            "-std=c11",
            "-O3",
            "-march=native",
            "-fopenmp",
            "-fPIC",
            "-shared",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-x",
            "c",
            "-",
            "-o",
            lib,
        ],
        input=source.encode(),
        check=True,
    )
    return (
        source,
        table,
        lib,
        {
            "form_sha256": digest(FORM),
            "fip_sha256": digest(binary),
            "grant_sha256": digest(work / "grant.bin"),
            "table_sha256": sha256(table.tobytes()).hexdigest(),
            "pilot_sha256": sha256(source.encode()).hexdigest(),
        },
    )
