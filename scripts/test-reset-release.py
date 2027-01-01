#!/usr/bin/env python3
"""Native Form component check for KernelReset, not release admission."""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def form(*args):
    return subprocess.run(
        [ROOT / "form", *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, timeout=180,
    )


def literal(data):
    # Keep parser depth bounded. Include every octet, even high zero bytes.
    lines = []
    tail = "rNil"
    for end in range(len(data), 0, -16):
        body = tail
        for b in reversed(data[max(0, end - 16):end]):
            body = f"(rCons (rAdd (rMul vn{b // 16} rSixteen) vn{b % 16}) {body})"
        tail = f"resetSuffix{end}"
        lines.append(f"def {tail} : RBytes := {body}")
    return "\n".join(lines + [f"def resetEmitted : RBytes := {tail}"])


def check(directory, kernel, data, reject=False):
    path = directory / "ResetLink.form"
    path.write_text(f"""import ReleaseResetLink
{kernel}

theorem resetSnapshot : ResetComponent (rsBytes @image) := resetComponent
{literal(data)}
theorem resetEmittedExecution : ResetComponent resetEmitted := resetSnapshot
theorem resetEmittedImage : REq RBytes resetEmitted (rsBytes @image) := rRefl RBytes resetEmitted
""")
    result = form("--check", "--kind", "rows", path)
    log = result.stdout
    if reject:
        line = next(i for i, text in enumerate(path.read_text().splitlines(), 1)
                    if text.startswith("theorem resetEmittedExecution :"))
        expected = f"{path}:{line}: declaration resetEmittedExecution failed type checking"
        if result.returncode != 1 or expected not in log.splitlines():
            raise RuntimeError("expected emitted execution mismatch:\n" + log[-800:])
    elif result.returncode or "checked resetEmittedImage by term" not in log:
        raise RuntimeError(log[-800:])


def main():
    with tempfile.TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as tmp:
        directory = Path(tmp)
        # The native resolver requires regular siblings. Freeze one private
        # source set for strict compilation and both proof roots.
        for module in (ROOT / "FormLang").glob("*.form"):
            shutil.copyfile(module, directory / module.name)
        source = directory / "KernelReset.form"
        output = directory / "reset.bin"
        build = form("--kind", "rows", source, output)
        if build.returncode or "checked reset_contract by term" not in build.stdout.splitlines():
            raise RuntimeError(build.stdout[-800:])
        kernel = source.read_text()
        data = output.read_bytes()
        if len(data) != 288:
            raise RuntimeError(f"expected 288 packed bytes, got {len(data)}")
        check(directory, kernel, data)
        # PC 5, field A: store through r18 instead of r19. Leave the entire
        # checked source and @image intact, changing only the emitted literal.
        offset = 5 * 32 + 8
        if data[offset] != 19:
            raise RuntimeError("expected store address register r19")
        drift = bytearray(data)
        drift[offset] = 18
        check(directory, kernel, drift, reject=True)
        # The small instruction fields do not entitle the proof to ignore
        # any of the seven high octets of a packed word.
        drift = bytearray(data)
        drift[-1] ^= 0x80
        check(directory, kernel, drift, reject=True)
        print(f"KernelReset: {len(data)} bytes linked to @image, totality, decoded store safety "
              "and dirty-range store minimum; address and high-octet drift rejected")


if __name__ == "__main__":
    main()
