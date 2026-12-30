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


def checked_rows(work, name, edit):
    # Form resolves imports only among regular siblings. Keep its exact library
    # prefix, without editing FormLang/ or leaving any generated files there.
    src = work / f"{name}.form"
    shutil.copyfile(HERE / src.name, src)
    queue = [src]
    for path in queue:
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                dep = line.split()[1] + ".form"
                dest = work / dep
                if not dest.exists():
                    shutil.copyfile(ROOT / "FormLang" / dep, dest)
                    queue.append(dest)
    rows = work / (name.lower() + ".bin")
    sp.run([FORM, "--kind", "form", src, rows], stdout=sp.DEVNULL, check=True)
    bad = work / f"Bad{name}.form"
    bad.write_text(src.read_text().replace(*edit))
    check = sp.run([FORM, "--check", bad], check=False, capture_output=True)
    if (
        check.returncode != 1
        or f"{name.lower()}Correct failed type checking".encode() not in check.stderr
    ):
        raise ValueError(
            f"Form did not reject a changed {name} for the expected reason"
        )
    return rows


def subtractions(rows, count, word):
    # Tiny experimental lowering. The emitted records, not the source text,
    # select both native operands. Reject anything other than straight-line
    # saturating subtraction with fresh destinations and initialized inputs.
    code = []
    for op, dst, a, b in struct.iter_unpack("<4Q", rows.read_bytes()):
        if op != 2 or dst != count + len(code) or a >= dst or b >= dst:
            raise ValueError(f"unexpected {rows.name} row")
        code.append(f"  {word} r{dst} = r{a} > r{b} ? r{a} - r{b} : 0;")
    if len(code) != 2:
        raise ValueError(f"wrong {rows.name} ABI")
    return "\n".join(code)


def grant(work, prefix="static inline", word="ulong"):
    rows = checked_rows(
        work,
        "Grant",
        ("granted = remaining - excess", "granted = remaining - allowance"),
    )
    return (
        f"{prefix} {word} grant({word} r0, {word} r1) {{\n"
        + subtractions(rows, 2, word)
        + "\n  return r3;\n}"
    )


def resident_inputs(work):
    table, identity = checked_fip(work)
    # Values are in 0..256 and no subtraction can increase them.
    body = grant(work, "FN", "uint")
    rows = checked_rows(
        work, "Debit", ("credit = fuel - taken", "credit = fuel - left")
    )
    body += "\nFN Debit debit(uint r0, uint r1, uint r2) {\n"
    body += subtractions(rows, 3, "uint") + "\n  Debit d = {r3, r4}; return d;\n}"
    image = b"".join(
        (FIP / f"{f}.form").read_bytes() for f in ("AppCase", "AppReply", "FpRun")
    )
    identity.update(
        grant_sha256=digest(work / "grant.bin"),
        debit_sha256=digest(rows),
        image_sha256=sha256(image).hexdigest(),
    )
    return body, table.tobytes(), image, identity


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


def checked_fip(work):
    if digest(FORM) != (ROOT / "bootstrap/form.sha256").read_text().split()[0]:
        raise ValueError("compiler does not match bootstrap/form.sha256")
    binary = work / "form-fip"
    sp.run(["bash", FIP / "build.sh", work], check=True, stdout=sp.DEVNULL)
    table = transitions(binary)
    return table, {
        "form_sha256": digest(FORM),
        "fip_sha256": digest(binary),
        "table_sha256": sha256(table.tobytes()).hexdigest(),
    }


def build(work):
    table, identity = checked_fip(work)
    body = grant(work)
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
            **identity,
            "grant_sha256": digest(work / "grant.bin"),
            "pilot_sha256": sha256(source.encode()).hexdigest(),
        },
    )
