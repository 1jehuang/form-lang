"""Refreshing file digests alone must not admit a different boot or mount policy."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

K = Path(__file__).resolve().parent
FORM = K.parents[1] / 'form'


def closure(name, source):
    """The Form module pin in breadth-first import order, with one edited root."""
    h = sha256()
    order, seen = [name], set()
    for current in order:
        if current in seen:
            continue
        seen.add(current)
        data = source if current == name else (K / (current + '.form')).read_bytes()
        h.update(current.encode() + b'\0' + data + b'\0')
        order.extend(re.findall(r'^import (\w+)$', data.decode(), re.M))
    return h.hexdigest(), seen


class BootPolicy(unittest.TestCase):
    def challenge(self, stem, edits):
        root = stem + '.form'
        text = (K / root).read_bytes()
        original, deps = closure(stem, text)
        profile = (K / 'Architecture.form').read_text()
        marker = 'module ' + stem + ' ' + original
        self.assertEqual(profile.count(marker), 1)
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
            tmp = Path(scratch)
            for dep in deps:
                path = dep + '.form'
                (tmp / path).write_bytes((K / path).read_bytes())
            (tmp / 'Architecture.form').write_text(profile)

            def check():
                return subprocess.run([FORM, '--check', tmp / root], text=True,
                                      capture_output=True, timeout=60)

            ok = check()
            self.assertEqual(ok.returncode, 0, ok.stderr)
            for proc, old, new, proof in edits:
                with self.subTest(proc=proc, change=new):
                    decl = 'ArchFlow_' + proof
                    self.assertIn('checked ' + decl + ' by term', ok.stdout + ok.stderr)
                    head, rest = text.decode().split('\nproc ' + proc, 1)
                    body, tail = rest.split('\nend\n', 1)
                    self.assertEqual(body.count(old), 1)
                    mutated = (head + '\nproc ' + proc + body.replace(old, new) + '\nend\n' + tail).encode()
                    digest, _ = closure(stem, mutated)
                    (tmp / root).write_bytes(mutated)
                    (tmp / 'Architecture.form').write_text(profile.replace(original, digest))
                    bad = check()
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn(decl + ' failed', bad.stdout + bad.stderr)

    def test_boot(self):
        self.challenge('Archive', [
            ('newcClear', 'n < 8', 'n < 7', 'newcClear_scan'),
        ])
        self.challenge('Identity', [
            ('kCredential', 'initrd == 1', 'initrd == 0', 'kCredential'),
            ('kCredential', 'return 10001', 'return 0', 'kCredential'),
        ])

    def test_descriptors(self):
        self.challenge('Fd', [
            ('fdOpen', 'flags & 0x2b0000', 'flags & 0x290000', 'fdOpen'),
            ('fdInstall', 'mtSnapshot node idx', 'mtSnapshot node 0', 'fdInstall_scan'),
        ])
        self.challenge('Event', [
            ('evCtl', 'kind & 0x200000', 'kind & 0x100000', 'evCtl'),
        ])
        self.challenge('Stat', [
            ('statCall', 'tmp = load64 node 56', 'tmp = load64 node 48', 'statCall_vnode'),
        ])

    def test_mounts(self):
        self.challenge('Storage', [
            ('mtMount', 'uid != 0', 'uid == 0', 'mtMount'),
            ('mtInstall', 'id != 3', 'id != 0', 'mtInstall'),
            ('mtSnapshot', 'idx * 4160', 'idx * 4096', 'mtSnapshot'),
            ('viewStatus', 'pid = load64 g 8', 'pid = load64 g 32', 'viewStatus'),
            ('viewProcs', 'state == 4', 'state == 5', 'viewProcs_scan'),
        ])


if __name__ == '__main__':
    unittest.main()
