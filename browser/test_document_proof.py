"""Real isolated renderer transactions and rejection tests for document evidence."""
import os
from pathlib import Path
import shutil
from struct import pack
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
try:
    from browser import build
finally:
    sys.path.pop(0)

proof = build.document_proof
BROWSER = Path(os.getenv('FORM_BROWSER', build.BINARY)).resolve()
SPEC = build.HERE / 'DocumentSpec.form'


def flipped(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


class DocumentProofTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case = proof.Case(511, 192, 2, 2, 3)
        cls.request, cls.reply = proof._capture(BROWSER, cls.case)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.source = self.work / 'form'
        self.source.mkdir()
        shutil.copyfile(SPEC, self.source / SPEC.name)

    def reject(self, request, response, reason):
        with self.assertRaisesRegex(ValueError, reason):
            proof.check_reply(self.source, request, response)

    def test_production_suite_and_external_replay(self):
        proof.check(BROWSER, self.source)
        self.assertEqual(list(self.work.iterdir()), [self.source])
        # Neither this viewport nor these CSS digits come from the gate suite.
        case = proof.Case(4096, 107, 4, 1, 2)
        request, reply = proof._capture(BROWSER, case)
        text = proof.check_reply(self.source, request, reply)
        self.assertIn('DocChecked page0 4096 107 4 1 2 1878 2218 107 image0', text)
        root = self.source / 'Receipt.form'
        root.write_text(text, encoding='ascii')
        replay = subprocess.check_output([proof.FORM, '--check', root], cwd=self.source,
                                         env={}, text=True, timeout=30)
        self.assertIn('checked document0 by term', replay.splitlines())

    def test_exact_input_even_when_actual_pixels_are_unchanged(self):
        other = self.request.replace(b'</div>', b'</DIV>')
        reply = subprocess.check_output([BROWSER, '--renderer'], input=other, env={}, timeout=10)
        self.assertEqual(reply[proof.HEADER:], self.reply[proof.HEADER:])
        self.reject(other, reply, 'declaration input0 failed type checking')

    def test_css_digits_constrain_the_observed_run(self):
        for digit, declaration in [('m', 'document0'), ('h', 'document0'), ('c', 'frame0')]:
            with self.subTest(digit=digit):
                other = self.case._replace(**{digit: 4})
                self.reject(other.request(), self.reply, f'declaration {declaration} failed type checking')

    def test_every_channel_and_both_sides_of_the_boundary(self):
        # x in [95,415), y in [0,120). Include both the first and last byte.
        for x, y, channel in [(0, 0, 0), (94, 1, 3), (95, 0, 1), (414, 119, 2),
                               (415, 119, 1), (273, 120, 0), (510, 191, 3)]:
            with self.subTest(x=x, y=y, channel=channel):
                offset = proof.HEADER + 4 * (y * self.case.width + x) + channel
                self.reject(self.request, flipped(self.reply, offset), 'declaration frame0 failed type checking')

    def test_correct_size_wrong_rounding_and_clipping(self):
        # A single perfectly rectangular run, but the odd pixel moved left.
        stride = 4 * self.case.width
        rows = (self.reply[i:i + stride] for i in range(proof.HEADER, len(self.reply), stride))
        shifted = self.reply[:proof.HEADER] + b''.join(r[-4:] + r[:-4] for r in rows)
        self.reject(self.request, shifted, 'declaration document0 failed type checking')
        case = proof.Case(480, 96, 9, 7, 0)
        request, reply = proof._capture(BROWSER, case)
        missing_last_row = reply[:-4 * case.width] + reply[proof.HEADER:proof.HEADER + 4] * case.width
        self.reject(request, missing_last_row, 'declaration document0 failed type checking')

    def test_framing_and_bounds(self):
        for request in [self.request[:-1], self.request + b'\0', flipped(self.request, 0),
                        flipped(self.request, 12), flipped(self.request, -1),
                        pack('<3I', 0, 159, 96) + self.request[12:],
                        pack('<3I', 0, 4096, 3073) + self.request[12:]]:
            self.reject(request, self.reply, 'invalid document')
        for offset in [0, 4, 28]:
            self.reject(self.request, flipped(self.reply, offset), 'invalid document frame header')
        for response in [b'', self.reply[:-1], self.reply + b'\0', self.reply * 2]:
            self.reject(self.request, response, 'truncated or trailing')
        noisy = self.reply[:proof.HEADER] + bytes(range(256)) + self.reply[proof.HEADER + 256:]
        self.reject(self.request, noisy, 'oversized document evidence')

    def test_comparison_and_reader_mutations_require_proofs(self):
        source = SPEC.read_text()
        changes = [('(fun (j : DocIndex) => no) i', '(fun (j : DocIndex) => yes) i', 'docBeforeZero'),
                   ('docInterval l x r', 'docInterval l x (docNext r)', 'docPointwise'),
                   ('=> pack b g r pad', '=> pack b r g pad', 'docPointwise')]
        for old, new, theorem in changes:
            with self.subTest(theorem=theorem):
                self.assertEqual(source.count(old), 1)
                root = self.source / SPEC.name
                root.write_text(source.replace(old, new))
                result = subprocess.run([proof.FORM, '--check', root], cwd=self.source, env={},
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f'declaration {theorem} failed type checking', result.stdout)
                self.reject(self.request, self.reply, 'unapproved document specification')

    def test_no_smaller_job_or_omitted_theorem(self):
        with patch.object(proof, 'CASES', proof.CASES[:-1]), self.assertRaisesRegex(ValueError, 'unapproved'):
            proof.check(BROWSER, self.source)
        claim = proof._claim
        with patch.object(proof, '_claim', lambda i, *args: claim(i, *args) if i else ''), \
                self.assertRaisesRegex(ValueError, 'Form rejected document evidence'):
            proof.check(BROWSER, self.source)

    def test_failed_document_evidence_cannot_publish(self):
        # Substitute a private copy of the actual production link. Its assembler
        # snapshot isn't available here, so bypass only the separate machine gate.
        def copy_link(work, exe):
            shutil.copy2(BROWSER, exe)
            shutil.copytree(self.source, work / 'form')

        capture = proof._capture

        def fault(exe, case):
            request, response = capture(exe, case)
            return request, flipped(response, -1)

        out = self.work / 'previous'
        pages = out / 'pages'
        pages.mkdir(parents=True)
        old = out / build.BINARY.name
        old.write_bytes(b'previous')
        page = pages / 'index.html'
        page.write_bytes(b'old page')
        with patch.object(build, 'link', copy_link), patch.object(build.machine_proof, 'check'), \
                patch.object(proof, '_capture', fault), self.assertRaisesRegex(ValueError, 'declaration frame0'):
            build.build(out)
        self.assertEqual(old.read_bytes(), b'previous')
        self.assertEqual(page.read_bytes(), b'old page')
        self.assertEqual(set(out.iterdir()), {old, pages})
        self.assertEqual(list(pages.iterdir()), [page])

    def test_publication_keeps_the_verified_candidate(self):
        def link(work, exe):
            exe.write_bytes(b'original')

        def replace(exe, source):
            exe.write_bytes(b'other')

        out = self.work / 'out'
        out.mkdir()
        previous = out / build.BINARY.name
        previous.write_bytes(b'previous')
        with patch.object(build, 'link', link), patch.object(build.machine_proof, 'check'), \
                patch.object(proof, 'check', replace), self.assertRaisesRegex(ValueError, 'candidate changed'):
            build.build(out)
        self.assertEqual(previous.read_bytes(), b'previous')
        self.assertEqual(list(out.iterdir()), [previous])


if __name__ == '__main__':
    unittest.main()
