#!/usr/bin/env python3
"""Check --model against admitted image bytes, assembly and complete work reports."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from form_objects import ROOT, with_image_claim


class Model(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def invoke(self, *args, reject=False):
        p = subprocess.run([compiler, *args], cwd=self.work, env={}, capture_output=True, timeout=120)
        self.assertEqual(p.returncode, int(reject), (args, p.stderr[-300:], p.stdout[-300:]))
        if reject:
            self.assertNotRegex(p.stdout, rb'(?m)^(assembly |Form work|target=|pc=|.*instructions=)')
        return p.stdout

    def test_audit_seal(self):
        # The kernel and the kit must agree even when all changed proofs
        # check. Catch a stale review pin here, before the full package run.
        names = ['ModelIndex', 'AccountSum']
        for line in (ROOT / 'FormLang/ModelIndex.form').read_text().splitlines():
            self.assertRegex(line, r'^import [A-Za-z0-9_]+$')
            names.append(line.split()[1])
        self.assertEqual(len(names), len(set(names)))
        closure = sha256()
        for name in names:
            path = f'FormLang/{name}.form'
            digest = sha256((ROOT / path).read_bytes()).hexdigest()
            closure.update(f'{digest}  {path}\n'.encode('ascii'))
        expected = closure.hexdigest()
        cells = struct.unpack('<8Q', expected.encode('ascii'))
        seal = f'# ModelIndex closure SHA-256: {expected}\n' + ''.join(
            f'[{200500+i}] = {word}\n' for i, word in enumerate(cells))
        self.assertEqual((ROOT / 'bootstrap/audit.form').read_text().count(seal), 1,
                         f'review ModelIndex closure in bootstrap/audit.form: {expected}')

    def image(self, src, raw, *variants, kind='form'):
        out = self.work / 'image'
        self.invoke('--kind', kind, src, out)
        data = out.read_bytes()
        self.assertEqual(data, raw)
        out.unlink()
        for flags in ((), *variants):
            with self.subTest(source=src, flags=flags):
                cost = self.invoke('--cost', *flags, src)
                model = self.invoke('--model', *flags, src)
                words = re.findall(rb"(?m)^pc=(\d+):.* \| (.*)$", model)
                self.assertEqual(words, [(str(pc).encode(), b" ".join(b"0x%016x" % w for w in row))
                                         for pc, row in enumerate(struct.iter_unpack("<4Q", data))])
                plain = re.sub(rb"(?m)^(pc=\d+:.*) \| .*$", rb"\1", model)
                # Compact cost summaries omit the per-PC table.
                if b"work = sum" not in cost:
                    accesses = re.findall(rb"(?m)^(pc=\d+):.*? (\b(?:read|write) .*)$", plain)
                    plain = plain.partition(b"work = sum")[0] + b"".join(
                        pc + b" " + access + b"\n" for pc, access in accesses)
                self.assertEqual(plain, cost, model)

    def test_account(self):
        self.image(ROOT / 'FormLang/AccountSum.form', struct.pack('<4Q', 1, 2, 0, 1))

    def test_images(self):
        src = self.work / 'Sample.form'
        for rows in [[(0, 0, 2**64 - 1, 0)], [(7, 0, 0, 0)],
                     [(6, 0, 0, 2), (3, 1, 0, 0)],
                     [(6, 0, 0, 2), (3, 1, 0, 0), (6, 1, 0, 2), (4, 0, 1, 0)],
                     [(0, 1, 1, 0), (6, 0, 0, 3), (2, 0, 0, 1), (7, 1, 2, 0)]]:
            text = f'A {len(rows)}\n' + '\n'.join(' '.join(map(str, row)) for row in rows)
            raw = b''.join(struct.pack('<4Q', *row) for row in rows)
            src.write_text(with_image_claim(text, raw))
            self.image(src, raw, ('--kind', 'form'), ('--kind', 'elf'),
                       ('--object', 'sample', '--homes', 'stack'), kind='rows')
        raw = struct.pack('<16Q', 16, 2, 0, 0, 20, 0, 0, 0, 22, 1, 0, 0, 21, 1, 0, 0)
        text = 'registers p\nvectors a b\na = [p]\nb = a + a\n[p] = b'
        original = with_image_claim(text, raw)
        src.write_text(original)
        self.image(src, raw, kind='rows')
        src.write_text(original.replace('a + a', 'a + b'))
        self.invoke('--model', src, reject=True)
        src.write_text(original)
        self.image(src, raw, kind='rows')
        out = self.work / 'prior'
        out.write_bytes(b'prior')
        for args in [('--unverified', src), ('--cost', src), ('--kind', 'serialized', src),
                     ('--kind', 'elf', src), (src, out), ()]:
            self.invoke('--model', *args, reject=True)
        self.assertEqual(out.read_bytes(), b'prior')


    def system(self, directory, names):
        pin = '2:' + sha256((directory / 'Model.form').read_bytes()).hexdigest() + ' ' + ' '.join(names)
        flags = ('--architecture', pin)
        root = directory / (names[0] + '.form')
        batch = self.work / 'batch'
        batch.mkdir()
        self.invoke('--assembly-set', *flags, root, batch)
        expected = b''
        for index, name in enumerate(names, 1):
            direct = self.work / (name + '.s')
            self.invoke('--assembly', *flags, directory / (name + '.form'), direct)
            body = direct.read_bytes()
            self.assertTrue(body)
            self.assertEqual(body, (batch / direct.name).read_bytes())
            expected += f'assembly {index} {len(body)}\n'.encode() + body
        cost = self.invoke('--cost', *flags, root)
        self.assertIn(b'instructions=', cost)
        expected += cost
        self.assertEqual(self.invoke('--model', *flags, root), expected)
        self.assertEqual(self.invoke('--model', root), expected)
        return expected

    def test_composed(self):
        self.system(ROOT / 'examples/flow/composed', ['Composed'])

    def test_peers(self):
        model = 'architecture 2\n'
        for name, proc in [('A', 'bump'), ('B', 'unused')]:
            source = f'system implements Model\nproc {proc} x\nx = x + 1\nreturn x\nend\n'
            (self.work / f'{name}.form').write_text(source)
            digest = sha256(f'{name}\0{source}\0'.encode()).hexdigest()
            model += (f'module {name} {digest}\nproc {proc} 1 -----/-----\n'
                      f'flow {proc} : ret (plus x1 (n 0x1))\n')
        (self.work / 'Model.form').write_text(model)
        expected = self.system(self.work, ['A', 'B'])
        root = self.work / 'A.form'
        peer = self.work / 'B.form'
        original = peer.read_bytes()
        for bad in (original.replace(b'+ 1', b'+ 2'), b'system implements Model\nproc'):
            peer.write_bytes(bad)
            self.invoke('--model', root, reject=True)
        peer.write_bytes(original)
        self.assertEqual(self.invoke('--model', root), expected)


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
