#!/usr/bin/env python3
"""Rehearse publication at committed HEAD. Never register or publish in the real tree."""

import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SPEC = "x86-64-sysv/levenshtein-vertical/avx2-v1"
MODULE = "FormLang.Levenshtein.VerticalCall"
TOY = "demo-copy/toy-v6/exact-scope"


def machine_image(repo, work, pointer):
    # Local admission checks the layout law, not the store destination or translation.
    leaf = work / pointer
    leaf.mkdir()
    source = leaf / "Vertical.form"
    source.write_text(f"""system implements Checked
machine .text
machine fk_1_vertical:
machine vpandn %ymm2,%ymm0,%ymm3
machine vpandn %ymm2,%ymm1,%ymm1
machine vpandn %ymm0,%ymm1,%ymm0
machine vmovdqu %ymm3,(%{pointer})
machine ret
layout Out where a : 8; b : 8; c : 8; d : 8
def Offset : Type2 := forall (X : Type1), (X -> X) -> X -> X
def At (a b : Offset) : Prop := forall (P : Offset -> Prop), P b -> P a
theorem outputSize : At Out_size 32 := by rfl
""")
    closure = hashlib.sha256(b"Vertical\0" + source.read_bytes() + b"\0").hexdigest()
    model = leaf / "Checked.form"
    model.write_text(f"""architecture 2
module Vertical {closure}
trust vertical 1
law outputSize : At Out_size 32
""")
    pin = f"2:{hashlib.sha256(model.read_bytes()).hexdigest()} Vertical"
    sp.run([repo / "form", "--assembly", "--architecture", pin, "Vertical.form", "raw.s"],
           cwd=leaf, check=True, timeout=60)
    sp.run(["as", "--64", "-o", "raw.o", "raw.s"], cwd=leaf, check=True)
    sp.run(["objcopy", "-O", "binary", "-j", ".text", "raw.o", "raw.bin"], cwd=leaf, check=True)
    return (leaf / "raw.bin").read_bytes()


class VerticalBounds(unittest.TestCase):
    def test_two_gates(self):
        # A different ordering from the Lean witness. Each bit is one legal
        # (A, B, X) row, so a winning register instruction must work on all six.
        rows = [(a, b, x) for a, b, x in product(range(2), repeat=3) if b <= a]

        def column(f):
            return sum(int(f(*row)) << i for i, row in enumerate(rows))

        initial = tuple(sum(row[j] << i for i, row in enumerate(rows)) for j in range(3)) + (0,) * 13
        m = column(lambda a, b, x: x and not a)
        p = column(lambda a, b, x: b or (a and not x))

        def possible(regs):
            values = set()
            for a, b in product(set(regs), repeat=2):
                values.update((a & b, (~a) & b, a | b, a ^ b))
            return values

        # Storing M at *any* prefix suffices even if its register is reused.
        states = {(initial, m in initial)}
        for depth, expected in enumerate((1, 225, 30103)):
            self.assertEqual(len(states), expected)
            self.assertFalse(any(stored and regs[0] == p for regs, stored in states))
            if depth == 2:
                break
            states = {(regs[:d] + (z,) + regs[d+1:], stored or z == m)
                      for regs, stored in states for z in possible(regs) for d in range(16)}
        self.assertTrue(any(stored and p in possible(regs) for regs, stored in states))


class VerticalRelease(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.repo = self.work / "checkout"
        revision = sp.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        sp.run(["git", "clone", "-q", "--local", "--no-hardlinks", "--no-checkout", ROOT, self.repo],
               check=True)
        sp.run(["git", "checkout", "-q", "--detach", revision], cwd=self.repo, check=True)
        proposal = json.loads((self.repo / "config/review/vertical-avx2-v1.json").read_text())
        self.assertEqual(list(proposal), [SPEC])
        self.entry = proposal[SPEC]
        self.registry = self.repo / "config/runtime-policies.json"
        self.policies = json.loads(self.registry.read_text())
        if SPEC in self.policies:
            self.assertEqual(self.policies.pop(SPEC), self.entry)

    def commit_registry(self, policies):
        # Record an actual proof-input revision in the disposable clone. Never
        # label changed fixture inputs with the production snapshot's revision.
        self.registry.write_text(json.dumps(policies, indent=2) + "\n")
        sp.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                "-c", "core.hooksPath=/dev/null", "commit", "--no-gpg-sign", "--allow-empty", "-qm",
                "Isolated registry fixture", "--only", "--", self.registry], cwd=self.repo, check=True)
        return sp.check_output(["git", "rev-parse", "HEAD"], cwd=self.repo, text=True).strip()

    def test_sealed_neighbors(self):
        """A future reseal must not splice the other key into the toy manifest."""
        table = self.repo / "bootstrap/host.txt"
        original = table.read_text()
        raw, bundle, host = (self.work / name for name in ("toy.bin", "toy.zip", "trial-form"))
        raw.write_bytes(b"\x01\x00")

        def publish(exe):
            return sp.run([exe, "--publish", raw, bundle, "--spec", TOY,
                           "--certificate", "ReleaseWitness.demoLiteral"], cwd=self.repo,
                          env={"PATH": ""}, capture_output=True, text=True, timeout=60)

        for policies in ({**self.policies, SPEC: self.entry}, {SPEC: self.entry, **self.policies}):
            with self.subTest(first=next(iter(policies))):
                revision = self.commit_registry(policies)
                snapshot = self.registry.read_bytes()
                # Simulate a coordinated reseal in this disposable clone only.
                # The real publisher has no flag to accept changed proof inputs.
                trial = original
                for row, value in [(188, hashlib.sha256(snapshot).hexdigest()), (577, revision)]:
                    trial, count = re.subn(rf"^{row} [a-f0-9]+$", f"{row} {value}", trial, flags=re.M)
                    self.assertEqual(count, 1)
                table.write_text(trial)
                sp.run(["./form", "--rebuild", host], cwd=self.repo, check=True, timeout=60)
                digest = hashlib.sha256(host.read_bytes()).hexdigest()
                (self.repo / "bootstrap/form.sha256").write_text(f"{digest}  form\n")
                result = publish(host)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                with zipfile.ZipFile(bundle) as z:
                    manifest = json.loads(z.read("manifest.json"))
                    self.assertEqual(manifest["format"], "formlang-form-certificate-v2")
                    self.assertEqual(z.read("config/runtime-policies.json"), snapshot)
                    self.assertEqual(manifest["proof_inputs_revision"], revision)
                    self.assertEqual(manifest["spec"], TOY)
                    self.assertEqual(manifest["contract"], policies[TOY])
                    self.assertTrue(manifest.keys().isdisjoint(policies))
                # Same host, same toy bytes, same valid JSON layout. A change
                # solely to the sibling's description must break the seal.
                original_bundle = bundle.read_bytes()
                changed = bytearray(snapshot)
                first = changed.index(json.dumps(self.entry["scope"]).encode()) + 1
                changed[first] ^= 0x20  # ASCII case of the first letter
                self.assertEqual(json.loads(changed)[TOY], policies[TOY])
                self.assertNotEqual(json.loads(changed)[SPEC], self.entry)
                self.registry.write_bytes(changed)
                refused = publish(host)
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn("missing or changed registry", refused.stderr)
                self.assertEqual(bundle.read_bytes(), original_bundle)

    def test_replay(self):
        work, repo, entry = self.work, self.repo, self.entry
        self.assertEqual(entry["policy"], MODULE + ".policy")
        self.assertIs(entry["runtime"], False)
        self.assertEqual(entry["metrics"], ["static instructions including store and RET", "artifact bytes"])
        self.assertTrue(entry["assumptions"] and entry["scope"])
        raw, bundle = work / "vertical.bin", work / "fixture.zip"
        sp.run(["lake", "build", "FormLang.Levenshtein"], cwd=repo, check=True)
        sp.run([sys.executable, "scripts/check-proof.py", "scripts/levenshtein/VerticalReview.lean"],
               cwd=repo, check=True)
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
                           "--spec", SPEC, "--certificate", proof],
                          cwd=repo, text=True, capture_output=True, timeout=240)

        # Exercise both decisions of the normal publisher. Only this disposable
        # clone gets a fixture registry. No override is exposed to candidates.
        self.registry.write_text(json.dumps(self.policies))
        denied = publish()
        self.assertNotEqual(denied.returncode, 0)
        self.assertIn("no approved release spec", denied.stderr)
        self.assertFalse(bundle.exists())
        revision = self.commit_registry({**self.policies, SPEC: entry})
        passed = publish()
        self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
        original = bundle.read_bytes()
        with zipfile.ZipFile(bundle) as archive:
            self.assertIsNone(archive.testzip())
            manifest = json.loads(archive.read("manifest.json"))
            self.assertEqual(manifest["format"], "formlang-certified-v2")
            artifact = archive.read("artifact.bin")
            self.assertEqual(artifact, good)
            self.assertEqual(manifest["git_revision"], revision)
            self.assertEqual(manifest["sha256"], hashlib.sha256(good).hexdigest())
            self.assertEqual(manifest["contract"], entry)
            self.assertEqual(manifest["spec"], SPEC)
            self.assertEqual(manifest["certificate"], MODULE + ".certificate")
            self.assertEqual(manifest["trusted_axiom_allowlist"], ["propext", "Classical.choice", "Quot.sound"])
            self.assertEqual(manifest["toolchain"], (repo / "lean-toolchain").read_text().strip())
            for mod in (MODULE, "FormLang.Runtime", "FormLang.RuntimeMemory"):
                name = mod.replace(".", "/") + ".lean"
                self.assertEqual(archive.read("sources/" + name), (repo / name).read_bytes())
            witness = work / "Witness.lean"
            witness.write_bytes(archive.read("Witness.lean"))
        sp.run(["lake", "env", "lean", witness], cwd=repo, check=True)
        canonical = machine_image(repo, work, "rdi")
        wrong_pointer = machine_image(repo, work, "rsi")
        self.assertEqual(canonical, good)
        self.assertEqual(wrong_pointer, good[:15] + b"\x1e\xc3")
        raw.write_bytes(canonical)
        replay = work / "replay.zip"
        sp.run(["./form", "--publish", raw, replay, "--spec", SPEC,
                "--certificate", MODULE + ".certificate"], cwd=repo, check=True, timeout=240)
        self.assertEqual(replay.read_bytes(), original)

        for name, data in {
            "wrong gate": good[:2] + b"\xdb" + good[3:],
            "wrong output": good[:15] + b"\x0f\xc3",
            "wrong pointer": wrong_pointer,
            "no store": good[:12] + b"\xc3",
            "no return": good[:-1],
            "extra byte": good + b"\x90",
            "padded but functional": good[:-1] + bytes.fromhex("c5 ed eb d2 c3"),
            "longer VEX3": bytes.fromhex("c4 e1 7d") + good[2:],
            # A tied implementation, but not the byte string named by this proof.
            "store then reuse ymm3": bytes.fromhex("c5 fd df da c5 fe 7f 1f c5 f5 df da c5 e5 df c0 c3"),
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
        print(f"{revision}: fixture ZIP replayed, nine alternative images and inline proof refused")


if __name__ == "__main__":
    unittest.main()
