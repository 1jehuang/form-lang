"""Review helper, not part of compilation. Recompute, never install, the target binding."""

import json
import re
import struct
from hashlib import sha256

from cases import LIB, ROOT, require

HOOK = """
def filterMain : GpuText -> GpuResult := gpuCompile kernel
def FilterSpec : GpuText -> GpuResult -> Prop := GpuSpec kernel
theorem filter_sound : forall (xs : GpuText), FilterSpec xs (filterMain xs) := gpu_sound kernel kernel_safe"""


def identity():
    # Just the plain def/theorem closure here. Refuse other syntax rather
    # than trusting an approximation of the production resolver.
    files, rows = set(), []

    def visit(name):
        if name in files:
            return
        files.add(name)
        for line in (LIB / (name + ".form")).read_text("ascii").splitlines():
            body = line.split("#")[0].strip()
            if not body:
                continue
            if body.startswith("import "):
                visit(body.split()[1])
            elif body.startswith(("def ", "theorem ")):
                rows.append(body)
            else:
                require(line[0].isspace() and rows, line)
                rows[-1] += " " + body

    visit("Gpu")
    source = "\n".join(rows).encode("ascii")
    return len(source), sha256(source).hexdigest()


def binding(digest):
    data = (digest + HOOK + "\0").encode("ascii")
    require(len(data) == 296, "review the packed binding bounds")
    cells = struct.unpack("<37Q", data)
    return [f"[{20000 + i}] = {cell}" for i, cell in enumerate(cells)]


def review(boot):
    size, digest = identity()
    source = (boot / "compile.form").read_text().split("gpu_prelude:\n")[1].split("\nexpansion:")[0]
    require(f"[9001] = {size}\n" in source and "# " + digest + "\n" in source, (size, digest))
    words = [line for line in source.splitlines() if line.startswith("[200")]
    require(words == binding(digest), "different GPU hook or pin")
    # Confirm that reviewers see the correct spelling next to each token.
    text = (LIB / "GpuTokens.form").read_text()
    literals = text.split('\n\n# "')[1:]
    require(
        len(literals) == text.count("\ndef gc") - text.count(" : Nat :=") - 3, "token inventory"
    )
    for entry in literals:
        quoted, body = entry.split("\n", 1)
        octets = bytes(int(s) for s in re.findall(r"\bgc(\d{2,3})\b", body))
        require(json.loads('"' + quoted) == octets.decode("ascii"), quoted)


if __name__ == "__main__":
    length, pin = identity()
    print("Normalized Gpu declarations:", length, pin)
    print("\n".join(binding(pin)))
    review(ROOT / "bootstrap")
