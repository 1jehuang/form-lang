#!/usr/bin/env python3
"""Rehearse publication from current files. Never register or publish in the real tree."""

import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import runpy
import shutil
import tempfile
import unittest
import zipfile

from release_replay import replay_bundle

ROOT = Path(__file__).resolve().parents[1]
SPEC = "x86-64-sysv/levenshtein-vertical/avx2-v1"
CERT = "ReleaseVertical.verticalLiteral"
TOY = "demo-copy/toy-v6/exact-scope"


def machine_image(repo, work, pointer):
    # Resealing the layout law must not authorize a different store destination.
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
trust vertical 1 assume ArchReady ArchNone ArchAll ArchAny ArchAny
law outputSize : At Out_size 32
""")
    pin = f"2:{hashlib.sha256(model.read_bytes()).hexdigest()} Vertical"
    compiler = repo / "form"
    options = ["--assembly", "--architecture"]
    if pointer == "rsi":
        rejected = sp.run([compiler, *options, pin, source.name, "rejected.s"], cwd=leaf,
                          capture_output=True, text=True, timeout=60)
        if (rejected.returncode != 1 or (leaf / "rejected.s").exists() or
                "invalid, cyclic or excessive architecture flow" not in rejected.stdout + rejected.stderr):
            raise AssertionError(f"expected wrong-pointer admission rejection: {rejected}")
        # Forge only the negative input for the independent publication check.
        options.insert(0, "--unverified")
        pin = pin.removeprefix("2:")
    sp.run([compiler, *options, pin, source.name, "raw.s"], cwd=leaf, check=True, timeout=60)
    sp.run(["as", "--64", "-o", "raw.o", "raw.s"], cwd=leaf, check=True)
    sp.run(["objcopy", "-O", "binary", "-j", ".text", "raw.o", "raw.bin"], cwd=leaf, check=True)
    return (leaf / "raw.bin").read_bytes()


class VerticalBounds(unittest.TestCase):
    def test_two_gates(self):
        # A different ordering from the Form witness. Each bit is one legal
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
        self.repo.mkdir()
        shutil.copy2(ROOT / "form", self.repo / "form")
        shutil.copytree(ROOT / "bootstrap", self.repo / "bootstrap")
        shutil.copytree(ROOT / "FormLang", self.repo / "FormLang",
                        ignore=shutil.ignore_patterns("*.lean"))
        self.registry = self.repo / "config/runtime-policies.json"
        self.registry.parent.mkdir()
        self.snapshot = (ROOT / "config/runtime-policies.json").read_bytes()
        self.registry.write_bytes(self.snapshot)
        self.policies = json.loads(self.snapshot)
        self.entry = self.policies.pop(SPEC)
        table = (self.repo / "bootstrap/host.txt").read_text()
        self.revision = re.search(r"^577 ([a-f0-9]+)$", table, re.M)[1]
        self.assertEqual(re.search(r"^188 ([a-f0-9]+)$", table, re.M)[1],
                         hashlib.sha256(self.snapshot).hexdigest())

    def test_sealed_neighbors(self):
        """A future reseal must not splice the other key into the toy manifest."""
        table = self.repo / "bootstrap/host.txt"
        original = table.read_text()
        raw, bundle, host = (self.work / name for name in ("toy.bin", "toy.zip", "trial-form"))
        raw.write_bytes(b"\x01\x00")

        def publish(exe):
            return sp.run([exe, "--publish", raw, bundle, "--spec", TOY,
                           "--certificate", "ReleaseWitness.demoLiteral"], cwd=self.repo,
                          env={"PATH": ""}, capture_output=True, text=True, timeout=240)

        for policies in ({**self.policies, SPEC: self.entry}, {SPEC: self.entry, **self.policies}):
            with self.subTest(first=next(iter(policies))):
                snapshot = (json.dumps(policies, indent=2) + "\n").encode()
                self.registry.write_bytes(snapshot)
                # Synthetic fixture revision, never the production revision.
                revision = hashlib.sha256(snapshot).hexdigest()[:len(self.revision)]
                # Simulate a coordinated reseal in this private copy only.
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
                self.assertEqual(bundle.read_bytes(), original_bundle)
                self.registry.write_bytes(snapshot)
                recovered = publish(host)
                self.assertEqual(recovered.returncode, 0, recovered.stdout + recovered.stderr)
                self.assertEqual(bundle.read_bytes(), original_bundle)

    def test_replay(self):
        work, repo, entry = self.work, self.repo, self.entry
        self.assertEqual(entry["policy"], "ReleaseVertical.verticalSpec")
        self.assertIs(entry["runtime"], False)
        self.assertEqual(entry["metrics"], ["static instructions including store and RET", "artifact bytes"])
        self.assertTrue(entry["assumptions"] and entry["scope"])
        raw, bundle = work / "vertical.bin", work / "fixture.zip"
        for field in ("inputs", "proofs"):
            self.assertIsInstance(entry[field], list)
            self.assertTrue(entry[field])
        runpy.run_path(str(ROOT / "scripts/build-vertical.py"))["assemble"](work)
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

        def publish(proof=CERT, spec=SPEC):
            return sp.run([repo / "form", "--publish", raw, bundle,
                           "--spec", spec, "--certificate", proof],
                          cwd=repo, text=True, capture_output=True, timeout=240)

        self.registry.write_text(json.dumps(self.policies))
        self.assertNotEqual(publish().returncode, 0)
        self.assertFalse(bundle.exists())
        self.registry.write_bytes(self.snapshot)
        passed = publish()
        self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
        original = bundle.read_bytes()
        with zipfile.ZipFile(bundle) as archive:
            self.assertIsNone(archive.testzip())
            manifest = json.loads(archive.read("manifest.json"))
            self.assertEqual(manifest["format"], "formlang-form-certificate-v2")
            artifact = archive.read("artifact.bin")
            self.assertEqual(artifact, good)
            self.assertEqual(manifest["proof_inputs_revision"], self.revision)
            self.assertEqual(manifest["sha256"], hashlib.sha256(good).hexdigest())
            self.assertEqual(manifest["contract"], entry)
            self.assertEqual(manifest["spec"], SPEC)
            self.assertEqual(manifest["certificate"], CERT)
            self.assertEqual(manifest["trusted_axioms"], [])
            digest = hashlib.sha256((repo / "form").read_bytes()).hexdigest()
            self.assertEqual(manifest["checker_sha256"], digest)
            for name in ("FormLang/ReleaseVertical.form", "FormLang/VPolicy.form",
                         "FormLang/Release.form", "config/runtime-policies.json", "bootstrap/form.sha256"):
                self.assertEqual(archive.read(name), (repo / name).read_bytes())
            self.assertTrue(archive.read("FormLang/Witness.form"))
        replay_bundle(repo / "form", bundle, work / "extracted", SPEC, CERT, entry)

        renamed = SPEC[:-1] + "2"
        changed = self.snapshot.replace(json.dumps(SPEC).encode(), json.dumps(renamed).encode(), 1)
        self.assertEqual(json.loads(changed), {**self.policies, renamed: entry})
        self.registry.write_bytes(changed)
        for key in (SPEC, renamed):
            self.assertGreater(publish(spec=key).returncode, 0)
            self.assertEqual(bundle.read_bytes(), original)
        self.registry.write_bytes(self.snapshot)
        recovered = publish()
        self.assertEqual(recovered.returncode, 0, recovered.stdout + recovered.stderr)
        self.assertEqual(bundle.read_bytes(), original)
        canonical = machine_image(repo, work, "rdi")
        wrong_pointer = machine_image(repo, work, "rsi")
        self.assertEqual(canonical, good)
        self.assertEqual(wrong_pointer, good[:15] + b"\x1e\xc3")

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
                self.assertEqual(bundle.read_bytes(), original)
        raw.write_bytes(good)
        for proof in ("ReleaseVertical.verticalSeal", "ReleaseInline.inlineLiteral"):
            refused = publish(proof)
            self.assertEqual(refused.returncode, 1)
            self.assertEqual(bundle.read_bytes(), original)
        print(f"{self.revision}: native ZIP replayed, nine alternative images and inline proof refused")


if __name__ == "__main__":
    unittest.main()
