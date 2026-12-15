#!/usr/bin/env python3
"""Rehearse publication at committed HEAD. Never register or publish in the real tree."""

import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PROFILE = "x86-64-sysv/levenshtein-vertical/avx2-v1"
MODULE = "FormLang.Levenshtein.VerticalCall"


class VerticalRelease(unittest.TestCase):
    def test_replay(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        work = Path(temp.name).resolve()
        repo = work / "checkout"
        revision = sp.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        sp.run(["git", "clone", "-q", "--local", "--no-hardlinks", "--no-checkout", ROOT, repo],
               check=True)
        sp.run(["git", "checkout", "-q", "--detach", revision], cwd=repo, check=True)
        proposal = json.loads((repo / "config/review/vertical-avx2-v1.json").read_text())
        entry = proposal[PROFILE]
        self.assertEqual(entry["policy"], MODULE + ".policy")
        self.assertIs(entry["runtime"], False)
        self.assertEqual(entry["metrics"], ["static instructions including store and RET", "artifact bytes"])
        self.assertTrue(entry["assumptions"] and entry["scope"])
        raw, bundle = work / "vertical.bin", work / "fixture.zip"
        sp.run(["lake", "build", "FormLang.Levenshtein"], cwd=repo, check=True)
        sp.run(["lake", "env", "lean", "--run", "scripts/EmitVertical.lean", raw], cwd=repo, check=True)
        good = raw.read_bytes()
        # Independent encoding check. No generated artifact is executed here.
        sp.run(["as", "--64", "-o", "ref.o"], cwd=work, text=True, check=True, input="""
            .intel_syntax noprefix
            .text
            vpandn ymm3,ymm0,ymm2
            vpandn ymm1,ymm1,ymm2
            vpandn ymm0,ymm1,ymm0
            vmovdqu [rdi],ymm3
            ret
        """)
        sp.run(["objcopy", "-O", "binary", "-j", ".text", "ref.o", "ref.bin"], cwd=work, check=True)
        self.assertEqual(len(good), 17)
        self.assertEqual(good, (work / "ref.bin").read_bytes())

        def publish(proof=MODULE + ".certificate"):
            return sp.run([sys.executable, "scripts/release-runtime.py", raw, bundle,
                           "--profile", PROFILE, "--certificate", proof],
                          cwd=repo, text=True, capture_output=True, timeout=240)

        # Exercise both decisions of the normal publisher. Only this disposable
        # clone gets a fixture registry. No override is exposed to candidates.
        registry = repo / "config/runtime-policies.json"
        policies = json.loads(registry.read_text())
        if PROFILE in policies:
            self.assertEqual(policies.pop(PROFILE), entry)
            registry.write_text(json.dumps(policies))
        denied = publish()
        self.assertNotEqual(denied.returncode, 0)
        self.assertIn("no approved timing policy", denied.stderr)
        self.assertFalse(bundle.exists())
        registry.write_text(json.dumps({**policies, PROFILE: entry}))
        passed = publish()
        self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
        original = bundle.read_bytes()
        with zipfile.ZipFile(bundle) as archive:
            manifest = json.loads(archive.read("manifest.json"))
            self.assertEqual(archive.read("artifact.bin"), good)
            self.assertEqual(manifest["git_revision"], revision)
            self.assertEqual(manifest["sha256"], hashlib.sha256(good).hexdigest())
            self.assertEqual(manifest["contract"], entry)
            self.assertEqual(manifest["profile"], PROFILE)
            self.assertEqual(manifest["certificate"], MODULE + ".certificate")
            witness = work / "Witness.lean"
            witness.write_bytes(archive.read("Witness.lean"))
        sp.run(["lake", "env", "lean", witness], cwd=repo, check=True)

        for name, data in {
            "wrong gate": good[:2] + b"\xdb" + good[3:],
            "wrong output": good[:15] + b"\x0f\xc3",
            "wrong pointer": good[:15] + b"\x1e\xc3",
            "no store": good[:12] + b"\xc3",
            "no return": good[:-1],
            "extra byte": good + b"\x90",
            "padded but functional": good[:-1] + bytes.fromhex("c5 ed eb d2 c3"),
        }.items():
            with self.subTest(change=name):
                raw.write_bytes(data)
                refused = publish()
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn("Type mismatch", refused.stdout + refused.stderr)
                self.assertEqual(bundle.read_bytes(), original)
        raw.write_bytes(good)
        inline = publish("FormLang.Levenshtein.VerticalRelease.certificate")
        self.assertNotEqual(inline.returncode, 0)
        self.assertIn("Type mismatch", inline.stdout + inline.stderr)
        self.assertEqual(bundle.read_bytes(), original)
        print(f"{revision}: fixture witness replayed, seven mutations and inline proof refused")


if __name__ == "__main__":
    unittest.main()
