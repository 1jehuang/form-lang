#!/usr/bin/env python3
"""Compile with no PATH, test both proof passes and require safe publication."""

import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from cases import LIB, ROOT, build, invoke, require
from registry import review


def check(host, work):
    review(host.parent / "bootstrap")
    invoke(host, work, "--check", LIB / "GpuPhaseTests.form")
    shaders = build(work, host)
    clang = shutil.which("clang")
    if clang:
        for file in sorted(shaders.glob("*.cl")):
            subprocess.run(
                [
                    clang,
                    "-target",
                    "spir64",
                    "-cl-std=CL3.0",
                    "-x",
                    "cl",
                    "-Werror",
                    "-fsyntax-only",
                    file,
                ],
                check=True,
                timeout=30,
            )
    print("PASS six checked byte fixtures" + (" and SPIR64 syntax" if clang else ""))
    valid = (work / "GpuExample.form").read_text()
    source = work / "Main.form"
    out, old = work / "output", b"preserve the previous artifact"
    ref = shaders / "GpuExample.cl"
    cmd = ["--kind", "opencl", source, out]
    tutorial = (ROOT / "docs/FORM-GPU.md").read_text().split("```text\n")[1].split("```")[0]
    for width in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        source.write_text(tutorial.replace("wg64", f"wg{width}"))
        invoke(host, work, *cmd)
        code = out.read_text()
        require(code.startswith(f"#define W {width}\n"), width)
        require("work_group_reduce_add(v0)" in code and "work_group_barrier" not in code, code)
    print("PASS all nine widths and no hidden local barrier on simple reduction")
    source.write_text(valid)
    invoke(host, work, "--check", *cmd[:-1])
    invoke(host, work, *cmd, "--reference", ref)
    require(out.read_bytes() == ref.read_bytes(), "reference mismatch")
    out.write_bytes(old)
    inode = out.stat().st_ino

    def reject(*args, why=b"", compiler=host):
        invoke(compiler, work, *args, error=why)
        require(out.stat().st_ino == inode and out.read_bytes() == old, "published bad kernel")

    reject(*cmd, "--reference", shaders / "GpuTickets.cl", why=b"differs")
    link = work / "link.cl"
    link.symlink_to(out)
    reject(*cmd[:-1], link, why=b"file publication failed")
    require(link.is_symlink() and link.readlink() == out, "replaced symlink")
    for flag in (
        "--unverified",
        "--check",
        "--eval",
        "--filter",
        "--bare-request",
        "--cost",
        "--model",
        "--proof-frame",
        "--assembly",
        "--kind=rows",
    ):
        reject(flag, *cmd, why=b"usage:")
    for flag in ("--object", "--architecture", "--spec"):
        reject(flag, "x", *cmd, why=b"usage:")
    reject(*cmd, "--kind", "rows", why=b"usage:")
    reject(*cmd, "--unverified", why=b"usage:")
    reject("--check", *cmd[:-1], "--reference", ref, why=b"usage:")
    reject("--check", "--unverified", *cmd[:-1], why=b"usage:")
    reject("--kind", "opencl", LIB / "ProgramSum.form", out, why=b"import matching Gpu")
    source.write_text("import Gpu\n")
    missing = work / "absent.cl"
    reject(*cmd[:-1], missing, why=b"kernel_safe")
    require(not missing.exists(), "created output without a kernel")
    # First check the module by itself to demonstrate that generic success,
    # including a cached report, isn't evidence for this particular target.
    for replacement in (
        "",
        "theorem unrelated : Truth := truth",
        "theorem kernel_safe : GpuSafe (gpuKernel wg1 (gpuOut g0)) := decide",
    ):
        candidate = valid.split("theorem kernel_safe")[0].replace("gpuBarrier", "") + replacement
        source.write_text(candidate)
        invoke(host, work, "--check", source)
        reject(*cmd, why=b"kernel_safe")
        reject("--check", *cmd[:-1], why=b"kernel_safe")
    source.write_text(
        valid.split("theorem kernel_safe")[0]
        + """def gpuExt : forall (a b : Prop), (a -> b) -> (b -> a) ->
  forall (P : Prop -> Prop), P a -> P b := %propext
theorem kernel_safe : GpuSafe kernel := gpuExt Truth Truth (fun (x : Truth) => x) (fun (x : Truth) => x)
  (fun (a : Prop) => GpuSafe kernel) decide
"""
    )
    report = invoke(host, work, "--check", source)
    require(b"kernel_safe by term axioms: propext" in report, "missing axiom control")
    reject(*cmd, why=b"invalid native proof frame")
    for before, after in [
        ("gpuBarrier", ""),
        ("gpuBarrier", "gpuBarrier (gpuPut tileA g2"),
        ("gpuGet g4 tileA", "gpuGet g4 tileB"),
        ("gpuOut g9", "gpuPut tileA g1 (gpuOut g9)"),
        ("gpuOne", "(gpuLoad deviceCell release)"),
        ("gpuOut g9", "gpuStore groupCell acquire g1 (gpuOut g9)"),
        ("gpuOne", "(gpuFetchAdd subgroup relaxed g1)"),
        ("gpuOne", "(gpuSelect g1 gpuBarrier g2)"),
        ("gpuOne", "(gpuByte h0 g0)"),
        ("wg64", "wg3"),
        ("gpuOut g9", "gpuOut g16"),
    ]:
        require(valid.count(before) == 1, before)
        text = valid.replace(before, after)
        if after.count("(") > after.count(")"):
            text = text.replace("gpuOut g9", "gpuOut g9)")
        source.write_text(text)
        reject(
            *cmd,
            why=b"failed type checking"
            if after not in ("wg3", "gpuOut g16")
            else b"unknown term name",
        )
    for injected in (
        "def filterMain : GpuText -> GpuResult := gpuCompile kernel",
        "def FilterSpec : GpuText -> GpuResult -> Prop := GpuSpec kernel",
        "theorem filter_sound : Truth := truth",
    ):
        source.write_text(valid + injected + "\n")
        reject(*cmd, why=b"duplicate")
    source.write_text(valid)
    print("PASS phase, evidence, type, mode, reference and no-publication controls")

    # Additional imports after the trusted prefix are fine. A changed
    # implementation anywhere in that prefix must never get published.
    (work / "Extra.form").write_text("def other : GpuReg := g1\n")
    source.write_text(valid.replace("import Gpu", "import Gpu\nimport Extra"))
    invoke(host, work, *cmd[:-1], work / "extra.cl", "--reference", ref)
    source.write_text(valid)
    for file, before, after, theorem in [
        ("GpuPhases", "yes yes yes no", "yes yes yes yes", b"gpu_write"),
        ("GpuPhases", "no no yes yes", "no yes yes yes", b"gpu_read"),
        ("GpuPhases", "r (gpuMark s t gpuReading)", "r (gpuMark s t gpuVisible)", b"gpu_admission"),
        ("GpuEmit", "gcEnd (gcFence t)", "gcEnd t", b"gpu_emission"),
        ("GpuEmit", "gcTile b (gcBankGet", "gcTile tileA (gcBankGet", b"gpu_emission"),
        ("GpuEmit", "gcBefore (gcIsLocal s)", "gcBefore no", b"gpu_emission"),
        ("GpuEmit", "gcInitialize (gcFence t)", "gcInitialize t", b"gpu_sound"),
        ("GpuEmit", "gcGroupScope gcDeviceScope", "gcGroupScope gcGroupScope", b"gpu_device_scope"),
        (
            "GpuEmit",
            "gcRelaxed gcAcquire gcRelease gcAcqRel",
            "gcRelaxed gcAcquire gcRelease gcRelease",
            b"gpu_acq_rel",
        ),
        (
            "GpuEmit",
            "gcOrder o (gcComma (gcRelaxed",
            "gcOrder o (gcComma (gcRelease",
            b"gpu_atomic",
        ),
        ("GpuEmit", "gcR i (gcSubWrap t)", "gcR i (gcWrap t)", b"gpu_sub_shuffle"),
        ("GpuEmit", "gcWork gcSub team", "gcWork gcWork team", b"gpu_team"),
        ("GpuTokens", "gcReg : GpuWriter := gcPut gc118", "gcReg : GpuWriter := gcPut gc119", None),
        ("Native", "def two : Nat", "def  two : Nat", None),
    ]:
        target = work / (file + ".form")
        data = target.read_text()
        require(data.count(before) == 1, (file, before))
        target.write_text(data.replace(before, after))
        if theorem:
            invoke(
                host, work, "--check", work / "Gpu.form", error=theorem + b" failed type checking"
            )
        else:
            invoke(host, work, "--check", work / "Gpu.form")
        reject(*cmd, why=b"import matching Gpu")
        target.write_text(data)
    print("PASS real proof mutations and transitive prelude authentication")

    # Change a byte proposed by the evaluator, after the initial verdict.
    # Only the fresh literal replay can catch this. The published output
    # is never a prefix, even when the first proposed byte was wrong.
    boot = work / "bootstrap"
    shutil.copytree(host.parent / "bootstrap", boot)
    proofs = boot / "proofs.form"
    data = proofs.read_text()
    marker = "[6000000 + n] = ch\n"
    require(data.count(marker) == 1, marker)
    proofs.write_text(
        data.replace(
            marker, "if n != 0 goto original_gpu_byte\nch = 90\noriginal_gpu_byte:\n" + marker
        )
    )
    mutant = work / "mutant"
    invoke(host, work, "--rebuild", mutant)
    reject(*cmd, compiler=mutant, why=b"failed type checking")
    reject("--check", *cmd[:-1], compiler=mutant, why=b"failed type checking")
    print("PASS corrupted byte proposal rejected on build and check")


if __name__ == "__main__":
    with TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
        check(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "form", Path(tmp))
