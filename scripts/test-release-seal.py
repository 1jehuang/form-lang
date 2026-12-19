#!/usr/bin/env python3
"""A reviewed digest selects a certificate; it cannot make an invalid proof true.

Rebuild only inside a private temporary directory. Check matching registry,
checker and artifact hashes even for the negative fixtures. No Git edits,
external prover or switch to disable the production gate.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SUM = struct.pack('<4Q', 1, 2, 0, 1)
INLINE = bytes.fromhex('c5cddfcb c5d5dfc3 c5fddfc6')
ADD = 'form-isa/add-u64/v1'
PROOF = 'ReleaseAdd.addLiteral'
VECTOR = 'x86-64-inline/levenshtein-vertical/avx2-v1'


def claim(data, proof=PROOF):
    return sha256(data).hexdigest() + '  ' + proof


class Seal(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(work.cleanup)
        self.work = Path(work.name).resolve()
        self.archive = self.work / 'out.zip'
        self.archive.write_bytes(b'previous publication')
        self.registry = self.work / 'config/runtime-policies.json'
        self.registry.parent.mkdir()
        self.table = self.work / 'bootstrap/host.txt'
        shutil.copytree(ROOT / 'bootstrap', self.table.parent)
        self.resources = self.table.read_text()
        real = json.loads((ROOT / 'config/runtime-policies.json').read_bytes())
        self.add, self.vector = real[ADD], real[VECTOR]
        (self.work / 'FormLang').mkdir()
        for pin in set(self.add['inputs'] + self.vector['inputs']):
            filename = 'FormLang/' + pin.split()[1] + '.form'
            shutil.copyfile(ROOT / filename, self.work / filename)

    def reseal(self, raw):
        self.registry.write_bytes(raw)
        stamp = sha256(raw).hexdigest()
        text = self.resources
        for key, value in [(188, stamp), (577, stamp[:40])]:
            text, count = re.subn(rf'^{key} [0-9a-f]+$', f'{key} {value}', text, flags=re.M)
            self.assertEqual(count, 1)
        self.table.write_text(text)
        trial = self.work / 'trial'
        subprocess.run([ROOT / 'form', '--rebuild', trial], cwd=self.work, env={},
                       check=True, stdout=subprocess.DEVNULL, timeout=180)
        digest = sha256(trial.read_bytes()).hexdigest()
        (self.table.parent / 'form.sha256').write_text(f'{digest}  form\n')

    def publish(self, key, error=None, *, data=SUM, proof=PROOF):
        (self.work / 'candidate').write_bytes(data)
        prior, status = self.archive.read_bytes(), self.archive.stat()
        result = subprocess.run(['./trial', '--publish', 'candidate', self.archive,
                                 '--spec', key, '--certificate', proof], cwd=self.work,
                                env={}, capture_output=True, text=True, timeout=240)
        log = result.stdout[-300:] + result.stderr[-500:]
        if error is None:
            self.assertEqual(result.returncode, 0, log)
            self.assertIn('checked admitted by term', result.stdout.splitlines())
            with ZipFile(self.archive) as z:
                self.assertEqual(z.read('artifact.bin'), data)
                self.assertEqual(json.loads(z.read('manifest.json'))['spec'], key)
            return
        self.assertEqual(result.returncode, 1, log)
        self.assertIn(error, result.stderr, log)
        self.assertTrue(os.path.samestat(status, self.archive.stat()))
        self.assertEqual(prior, self.archive.read_bytes())

    def test_digest_does_not_grant_admission(self):
        # One synthetic seal covers several independent failures. In particular
        # the omitted module still exists on disk; replay may not fetch it.
        changed = SUM[:-1] + b'\x01'
        partial = [pin for pin in self.add['inputs'] if not pin.endswith('  ReleaseAddWord')]
        self.assertEqual(len(partial) + 1, len(self.add['inputs']))
        entries = {
            ADD: self.add,
            'changed': dict(self.add, proofs=[claim(changed)]),
            'wrong-task': dict(self.add, policy='ReleaseAdd.doubleSpec'),
            'weaker': dict(self.add, proofs=[claim(SUM, 'ReleaseAdd.aSum')]),
            'drop-runtime': dict(self.add, runtime=False),
            'invent-runtime': dict(self.vector, runtime=True),
            'absent': dict(self.add, inputs=partial),
            'ambiguous': dict(self.add, proofs=[claim(SUM), claim(SUM, 'ReleaseAdd.swapLiteral')]),
            'malformed': dict(self.add, policy='ReleaseAdd.addSpec extra'),
            'wrong-module': dict(self.add, proofs=[claim(SUM, 'Other.addLiteral')]),
        }
        self.reseal(json.dumps(entries).encode())
        self.publish(ADD)
        self.publish('changed', 'sealedImage failed type checking', data=changed)
        self.publish('wrong-task', 'sealedImage failed type checking')
        self.publish('weaker', 'sealedImage failed type checking', proof='ReleaseAdd.aSum')
        self.publish('drop-runtime', 'sealedSpec failed type checking')
        self.publish('invent-runtime', 'sealedSpec failed type checking', data=INLINE,
                     proof='ReleaseInline.inlineLiteral')
        self.publish('absent', 'invalid import snapshot')
        self.publish('ambiguous', 'unregistered certificate')
        self.publish('malformed', 'qualified ASCII')
        self.publish('wrong-module', 'qualified ASCII', proof='Other.addLiteral')

        word = self.work / 'FormLang/ReleaseAddWord.form'
        original = word.read_bytes()
        word.write_bytes(original + b'\n')
        self.publish(ADD, 'missing or changed')
        word.unlink()
        self.publish(ADD, 'missing or changed')
        backup = self.work / 'same'
        backup.write_bytes(original)
        word.symlink_to(backup)
        self.publish(ADD, 'missing or changed')
        word.unlink()
        backup.rename(word)
        self.publish(ADD, '1..4096', data=bytes(4097))
        self.publish(ADD, '1..4096', data=b'')
        pin = self.table.parent / 'form.sha256'
        digest = sha256((self.work / 'trial').read_bytes()).hexdigest()
        for record in ('0' * 64 + '  form\n', f'{digest}\n', f'{digest}  fake\n'):
            with self.subTest(pin=record):
                pin.write_text(record)
                self.publish(ADD, 'checker pin')

    def test_metadata_is_mandatory(self):
        # Exercise the native tokenizer, not just Python's JSON decoder.
        for field, value in [('scope', ' \u2000\t'), ('assumptions', []),
                             ('metrics', []), ('metrics', ['units', '\n\u00a0']),
                             ('runtime', 'true'), ('inputs', []), ('proofs', [])]:
            with self.subTest(field=field, value=value):
                self.reseal(json.dumps({ADD: dict(self.add, **{field: value})}).encode())
                self.publish(ADD, 'invalid registry')
        row = json.dumps({ADD: self.add}).encode()
        for bad in (row[:-1] + b',' + row[1:], row.replace(b'"runtime":', b'"runtime":true,"runtime":')):
            self.reseal(bad)
            self.publish(ADD, 'invalid registry')


if __name__ == '__main__':
    unittest.main()
