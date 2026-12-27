"""Script alias selection: real flow refusal and independent policy controls."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parent
FORM = KERNEL.parents[1] / 'form'


class AliasContract(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ('Words', 'Script', 'ScriptFlow', 'ScriptPolicy', 'Architecture'):
            path = KERNEL / (name + '.form')
            (self.root / path.name).write_bytes(path.read_bytes())

    def check(self, module, expected):
        result = subprocess.run([FORM, '--check', module + '.form'], cwd=self.root,
                                text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, expected, result.stderr)
        return result

    def test_owner_guard(self):
        source = self.root / 'Script.form'
        text = source.read_text()
        guard = 'if tag != node goto owner'
        self.assertEqual(text.count(guard), 1)
        source.write_text(text.replace(guard, 'if tag == node goto owner'))
        stale = self.check('Script', 1)
        digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                              stale.stderr)
        self.assertIsNotNone(digest, stale.stderr)
        # Refresh only the local module closure. Never change the contract.
        profile = self.root / 'Architecture.form'
        original = profile.read_text()
        updated, count = re.subn(r'(?m)^module Script [0-9a-f]{64}$',
                                 'module Script ' + digest[1], original)
        self.assertEqual(count, 1)
        self.assertNotEqual(updated, original)
        profile.write_text(updated)
        self.assertEqual(self.check('Script', 1).stderr,
                         'declaration ArchFlow_scriptBinding failed type checking\n')

    def test_alias_laws(self):
        good = self.check('ScriptPolicy', 0).stdout.splitlines()
        for module, old, new, occurrences, theorem in (
            ('ScriptFlow', 'eq target node (ret entry) owner', 'eq target node owner owner',
             1, 'ScriptBindingChecked'),
            ('ScriptFlow', '(script entry data size)', '(script node data size)',
             1, 'ScriptPolicyChecked'),
            # Change both the law and the proof binder, not just their agreement.
            ('ScriptPolicy', '(selected : P (ret entry))', '(selected : P (ret node))',
             2, 'ScriptAliasChecked'),
        ):
            with self.subTest(theorem=theorem):
                self.assertIn(f'checked {theorem} by term', good)
                target = self.root / (module + '.form')
                original = target.read_text()
                self.assertEqual(original.count(old), occurrences)
                try:
                    target.write_text(original.replace(old, new))
                    bad = self.check('ScriptPolicy', 1)
                    self.assertRegex(bad.stderr, rf'^ScriptPolicy\.form:\d+: declaration {theorem} failed type checking\n\Z')
                finally:
                    target.write_text(original)


if __name__ == '__main__':
    unittest.main()
