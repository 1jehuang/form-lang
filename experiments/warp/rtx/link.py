"""Local-only Form proof build, Warp linking and NVRTC compilation. Never runs a GPU."""

import os
import re
import subprocess as sp
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUST = Path.home() / "justrust-clean-room"
FORM = "0645cbca76268e63b7997e0b011af77ed169b1bb"
WARP = "33e879ca531ff958062ded6f409abe597e56c527"
CHECKER = "1272776015f02f33be9756b9430e939f8f76b315e39b71344e6b101d8376f315"
TYPED = {
    "Gate": (
        "a794e86406659b671b4427214589f0225726205f72f242f27959f869c0bc98bd",
        "gpuShuffle g4 g0 g3",
        "gpuGet g4 tileA g3",
    ),
    "Vote": (
        "9545f1ede4b8ca5d4e6335b13c0da5ed6014b5efad095d825ef2c3064b0a6b8e",
        "gpuSet g1 (gpuReduce workgroup gpuMax g0)",
        "gpuGet g1 tileA g0",
    ),
}
SCALARS = {
    "Grant": (2, "granted = remaining - excess", "granted = remaining - allowance"),
    "Debit": (3, "credit = fuel - taken", "credit = fuel - left"),
}
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "os")]
from build import subtractions
from cubins import PRELUDE
from devices import cubin


def require(cond, why):
    if not cond:
        raise ValueError(why)


def digest(data):
    return sha256(data).hexdigest()


def blob(repo, rev, path):
    return sp.check_output(
        [
            "git",
            "--no-replace-objects",
            "--no-lazy-fetch",
            "cat-file",
            "blob",
            f"{rev}:{path}",
        ],
        cwd=repo,
        timeout=10,
    )


def rust(path):
    return blob(RUST, WARP, "experiments/gpu/" + path)


def typed(name, program):
    # Only these two literal Form artifacts. Substitute the input and output
    # lanes with a private argument and result. No pointer from a mailbox.
    require(digest(program) == TYPED[name][0], f"unreviewed {name} byte image")
    body = program.decode("ascii").split("  v0=src[gid];\n")[1]
    body = body.replace("work_group_barrier(CLK_LOCAL_MEM_FENCE)", "__syncthreads()")
    body = body.replace("work_group_reduce_max(", "team_max(").replace("%W", "%64u")
    body = body.replace("dst[gid]=", "return ")
    body = re.sub(r"(?m)^  (v[1-9ab])=", r"  uint \1=", body)
    return (
        f"FN uint form_{name.lower()}(uint v0, uint *swap, uint *pair) {{\n"
        + ("  const uint lid = threadIdx.x;\n" if "lid" in body else "")
        + body.replace("team_max(", "team_max(pair, ")
    )


def policies(work):
    checker = work / "form"
    data = blob(ROOT, FORM, "form")
    require(digest(data) == CHECKER, "wrong Form compiler")
    checker.write_bytes(data)
    checker.chmod(0o500)
    todo = ["Gpu", "ProgramResult"]
    for dep in todo:
        source = blob(ROOT, FORM, f"FormLang/{dep}.form")
        (work / f"{dep}.form").write_bytes(source)
        for imported in re.findall(r"^import (\w+)", source.decode(), re.MULTILINE):
            if imported not in todo:
                todo.append(imported)
    parts = []
    for name, (_, old, new) in {**TYPED, **SCALARS}.items():
        is_gpu = name in TYPED
        src = work / f"{name}.form"
        text = (
            (HERE / src.name).read_text()
            if is_gpu
            else blob(ROOT, FORM, f"experiments/warp/{src.name}").decode()
        )
        src.write_text(text)
        kind = "opencl" if is_gpu else "form"
        out = work / f"{name}.bin"
        sp.run(
            [checker, "--kind", kind, src, out],
            check=True,
            timeout=35,
            stdout=sp.DEVNULL,
            cwd=work,
        )
        require(text.count(old) == 1, "missing negative control")
        bad = work / f"Bad{name}.form"
        bad.write_text(text.replace(old, new))
        command = [checker, "--check"] + (["--kind", kind] if is_gpu else [])
        failure = sp.run(
            [*command, bad], check=False, cwd=work, capture_output=True, timeout=35
        )
        proof = "kernel_safe" if is_gpu else name.lower() + "Correct"
        require(
            failure.returncode == 1
            and f"{proof} failed type checking".encode() in failure.stderr,
            f"missing negative control for {name}",
        )
        if is_gpu:
            parts.append(typed(name, out.read_bytes()))
        else:
            count = SCALARS[name][0]
            args = ", ".join(f"uint r{i}" for i in range(count))
            result, value = (
                ("uint", "r3") if count == 2 else ("uint2", "make_uint2(r3,r4)")
            )
            parts.append(
                f"FN {result} {name.lower()}({args}) {{\n"
                + subtractions(out, count, "uint")
                + f"\n return {value};\n}}"
            )
    return "\n".join(parts)


def compiler():
    entry = rust("warp/compiler.cl").decode("ascii")
    body = entry.split("kernel void compile_batch")[0]
    for header in ("front.h", "native.h", "regs.h", "slice.h"):
        mark = f'#include "{header}"'
        require(body.count(mark) == 1, "Warp header boundary")
        body = body.replace(
            mark, "" if header == "slice.h" else rust("warp/" + header).decode()
        )
    body = re.sub(r"\b(?:global|constant)\s+", "", body)
    return body.replace("static inline ", "FN ")


def build():
    with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
        checked = policies(Path(path))
    source = PRELUDE + (HERE / "epoch.cu").read_text()
    require(
        source.count("/* POLICIES */") == source.count("/* WARP */") == 1,
        "link boundary",
    )
    source = source.replace("/* POLICIES */", checked).replace("/* WARP */", compiler())
    code, log = cubin(source, 120)
    names = re.findall(r"Compiling entry function '([^']+)'", log)
    require(
        sorted(names) == ["compare_all", "fanout", "produce", "retire"],
        "unexpected entry",
    )
    require("warning" not in log.lower(), log)
    return code, {
        "form": FORM,
        "warp": WARP,
        "source": digest(source.encode()),
        "cubin": digest(code),
        "ptxas": log,
        "typed": {k: v[0] for k, v in TYPED.items()},
    }


if __name__ == "__main__":
    print(build()[1])
