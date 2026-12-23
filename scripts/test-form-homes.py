"""Linux x86-64 SysV direct object tests. Requires a rebuilt ./form and cc.

--homes V:NAME[,V:NAME...] pins mentioned virtual registers (decimal 0..26,
no leading zero) to distinct lowercase hardware names. Unspecified homes stay
allocator-selected. Arguments 0..5 retain their ABI slots when mentioned,
scalar temporary results require rax, and arg3 reserves rdx. --homes stack
forces the immediate-base stack ABI. Neither form permits a mode fallback.
As for default placement, callers must define temporaries before reading them.
"""
import ctypes
from pathlib import Path
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

from form_objects import ROOT, with_image_claim


class Homes(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.compiler = ROOT / 'form'
        self.source = self.work / 'leaf.form'
        self.source.write_text(with_image_claim('S L 7 9\nP 6 0 7',
                                                 struct.pack('<8Q', 0, 7, 9, 0, 1, 6, 0, 7)))
        self.index = 0

    def build(self, homes=None, *extra, reject=False, diagnostic='', direct=True):
        self.index += 1
        obj = self.work / f'{self.index}.o'
        args = ['--object', 'leaf', '--return', '6'] if direct else []
        if homes is not None:
            args.extend(['--homes', homes])
        run = subprocess.run([self.compiler, *args, *extra, self.source, obj], cwd=self.work,
                             capture_output=True, text=True)
        if reject:
            self.assertNotEqual(run.returncode, 0, homes)
            self.assertFalse(obj.exists())
            self.assertIn(diagnostic, run.stderr)
            return
        self.assertEqual(run.returncode, 0, run.stderr)
        lib = obj.with_suffix('.so')
        subprocess.run(['cc', '-shared', obj, '-o', lib], check=True)
        leaf = ctypes.CDLL(str(lib)).leaf
        leaf.argtypes = [ctypes.c_uint64] * 3
        leaf.restype = ctypes.c_uint64
        for x in (0, 13, 2**64 - 1):
            self.assertEqual(leaf(x, 0, 0), (x + 9) % 2**64)
        return obj.read_bytes()

    def test_placements(self):
        auto = self.build()
        self.assertEqual(auto, self.build('0:rdi,6:rax,7:rsi'))
        for hw, name in enumerate('rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12'.split()):
            if name in ('rax', 'rsp', 'rdi'):
                continue
            with self.subTest(name=name):
                image = self.build('7:' + name)
                self.assertEqual(image[84:94], bytes([72 + hw // 8, 184 + hw % 8]) +
                                 struct.pack('<Q', 9))
        self.assertEqual(self.build('6:rax,7:r10'), self.build('7:r10'))
        self.assertEqual(self.build('stack')[64:66], b'\x31\xc0')
        self.assertEqual(self.build('7:r10', '--base', 'arg3')[77:79], b'\x49\xba')

    def test_costed_program(self):
        # Run the same two objects for which the machine gate proves costs.
        # The stronger Satisfies proof must erase, not change the code.
        controls = {place: self.build(place) for place in ('6:rax,7:r10', 'stack')}
        self.source = ROOT / 'FormLang' / 'ProgramLeaf.form'
        for place, control in controls.items():
            with self.subTest(place=place):
                self.assertEqual(self.build(place), control)

    def test_invalid(self):
        for choice in ('0:rax', '7:rdi', '6:r10', '7:rax', '1:rsi', '27:r8', '07:r8',
                       '7:rsp', '7:r13', '7:r14', '7:r15', '7:R10', '7:r10x', '7:r',
                       '7:r10,', '7:r10,7:r11', '6:rax,7:rax', 'stack,7:r10', 'stackx',
                       '7=r10', '7: r10', '99999999999999999999999:r8'):
            with self.subTest(choice=choice):
                self.build(choice, reject=True, diagnostic='invalid register placement')
        for choice in ('stack', '7:rdx'):
            self.build(choice, '--base', 'arg3', reject=True)
        self.build('stack', '--homes', 'stack', reject=True)
        self.build('stack', direct=False, reject=True)
        self.source.write_text('S L 7 9\nP 6 0 7')
        self.build('7:r10', reject=True, diagnostic='missing implementation proof')

    def test_pressure(self):
        rows = [(0, r, 9, 0) for r in range(7, 19)] + [(1, 6, 0, 7)]
        self.source.write_text(with_image_claim(''.join(f'S L {r} 9\n' for r in range(7, 19)) +
                                                 'P 6 0 7', b''.join(struct.pack('<4Q', *r) for r in rows)))
        self.assertEqual(self.build(), self.build('stack'))
        self.build('7:r10', reject=True, diagnostic='more register names')

    def test_corrupt_allocator(self):
        # A legal but different placement matches the emitted code. Only the
        # independent request in the decoder distinguishes this from success.
        boot = shutil.copytree(ROOT / 'bootstrap', self.work / 'bootstrap')
        path = boot / 'homes.form'
        original = path.read_text()
        marker = 'requests:\n'
        self.assertEqual(original.count(marker), 1)
        injection = ('[14057] = 11\nif [14058] == 16 goto real_requests\n'
                     '[14108] = 17\nreal_requests:\n')
        path.write_text(original.replace(marker, marker + injection))
        self.compiler = self.work / 'mutant'
        subprocess.run([ROOT / 'form', '--rebuild', self.compiler], cwd=self.work, check=True)
        self.build('7:r11')
        self.build('7:r10', reject=True, diagnostic='x86-64 translation failed')
        self.build('7:r11,8:r10', reject=True, diagnostic='x86-64 translation failed')


if __name__ == '__main__':
    unittest.main()
