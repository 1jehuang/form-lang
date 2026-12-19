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
    path.write_text(f"""import ReleaseReset
{kernel}

theorem resetSnapshot : ResetExecution (rsBytes @image) := resetExecution
{literal(data)}
theorem resetEmittedExecution : ResetExecution resetEmitted := resetSnapshot
theorem resetEmittedImage : REq RBytes resetEmitted (rsBytes @image) := rRefl RBytes resetEmitted
""")
    result = form("--check", path)
    log = result.stdout
    if reject:
        expected = "declaration resetEmittedExecution failed type checking"
        if result.returncode <= 0 or expected not in log.splitlines():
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
        build = form("--kind", "form", source, output)
        if build.returncode or "checked reset_contract by term" not in build.stdout:
            raise RuntimeError(build.stdout[-800:])
        kernel = source.read_text()
        data = output.read_bytes()
        check(directory, kernel, data)
        # PC 5, field A: store through r18 instead of r19. Leave the entire
        # checked source and @image intact, changing only the emitted literal.
        offset = 5 * 32 + 8
        if data[offset] != 19:
            raise RuntimeError("expected store address register r19")
        drift = bytearray(data)
        drift[offset] = 18
        check(directory, kernel, drift, reject=True)
        print(f"KernelReset: {len(data)} bytes linked to @image and ResetExecution, address drift rejected")


if __name__ == "__main__":
    main()
