#!/usr/bin/env python3
"""Source-side regression check, run before the kernel suites.

Replaces `lean --run scripts/kernel/Imports.lean` (Lean is frozen, see
scripts/check-lean-frozen.py). It walks the import headers of the same roots and
fails if any kernel or architecture module reaches FormLang.Sys.Core.

The Lean sources are hash-frozen and can only be deleted, so the header syntax
seen here is fixed. Headers are parsed strictly: leading comments, `prelude`, and
`import` lines, and anything else ends the header. Any line we can't read in the
header is an error, never skipped. Run with --self-test to check that a planted
Sys.Core import is rejected.
"""
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
IMPORT = re.compile(r"^import\s+(.+)$")
MODULE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")


def header_imports(path: pathlib.Path) -> list[str]:
    text = path.read_text()
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    mods: list[str] = []
    for raw in text.splitlines():
        line = raw.split("--", 1)[0].strip()
        if not line or line == "prelude":
            continue
        m = IMPORT.match(line)
        if not m:
            break
        for mod in m.group(1).split():
            if not MODULE.match(mod):
                raise SystemExit(f"invalid import header: {path}: {raw!r}")
            mods.append(mod)
    return mods


def family(d: pathlib.Path, stem: str) -> list[pathlib.Path]:
    roots = sorted(p for p in d.iterdir() if p.name.startswith(stem) and p.name.endswith(".lean"))
    if not roots:
        raise SystemExit(f"no kernel sources: {d}/{stem}*.lean")
    return roots


def check(base: pathlib.Path) -> str:
    fixed = [base / "FormLang/Architecture.lean", base / "FormLang/Backend/Rv64Main.lean",
             base / "FormLang/Backend/X64Main.lean"]
    roots = fixed + family(base / "FormLang/Sys", "K") + family(base / "FormLang/Architecture", "")
    pending = [(p, [str(p.relative_to(base))]) for p in roots]
    seen: set[pathlib.Path] = set()
    while pending:
        path, chain = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for mod in header_imports(path):
            if mod == "FormLang.Sys.Core":
                raise SystemExit("kernel reaches Sys.Core: " + " -> ".join(chain))
            dep = base / (mod.replace(".", "/") + ".lean")
            if mod.startswith("FormLang.") or dep.exists():
                pending.append((dep, chain + [str(dep.relative_to(base))]))
    return f"PASS: {len(roots)} kernel roots, {len(seen)} local sources without Sys.Core"


def self_test() -> None:
    with tempfile.TemporaryDirectory() as t:
        b = pathlib.Path(t)
        for rel in ["FormLang/Architecture.lean", "FormLang/Backend/Rv64Main.lean",
                    "FormLang/Backend/X64Main.lean", "FormLang/Architecture/A.lean"]:
            (b / rel).parent.mkdir(parents=True, exist_ok=True)
            (b / rel).write_text("/- doc -/\nimport FormLang.Sys.KLeaf\n")
        (b / "FormLang/Sys").mkdir(parents=True, exist_ok=True)
        (b / "FormLang/Sys/KLeaf.lean").write_text("import FormLang.Sys.Mid\n")
        (b / "FormLang/Sys/Mid.lean").write_text("-- c\nimport FormLang.Sys.Core\n")
        (b / "FormLang/Sys/Core.lean").write_text("")
        try:
            check(b)
        except SystemExit as e:
            assert "kernel reaches Sys.Core" in str(e), e
            print("self-test: planted Sys.Core import rejected")
            return
        raise SystemExit("self-test FAILED: planted Sys.Core import accepted")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        self_test()
    else:
        print(check(ROOT))
