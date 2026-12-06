"""Integration controls for check-experiment-imports.py using the repository toolchain."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent


class ImportBoundary(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.write('lean-toolchain', (SCRIPTS.parent / 'lean-toolchain').read_text())
        self.write('lakefile.toml', '''name = "fixture"
[[lean_lib]]
name = "Lib"
roots = ["Production"]
[[lean_exe]]
name = "ship"
root = "Ship.Main"
''')
        self.write('Production.lean', '-- import FormLang.Experiments.Pilot\n')
        self.write('Ship/Main.lean', 'import Bridge\n')
        self.write('Bridge.lean', '/- /- nested -/ import FormLang.Experiments.Pilot -/\n')
        self.write('FormLang/Experiments/Pilot.lean', '')
        self.write('Unshipped.lean', 'import FormLang.Experiments.Pilot\n')

    def write(self, path, text):
        path = self.repo / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def gate(self, expected):
        result = subprocess.run([sys.executable, SCRIPTS / 'check-experiment-imports.py',
                                 '--repo', self.repo], capture_output=True, text=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result.stderr

    def test_clean_with_unreachable_experiment(self):
        self.gate(0)

    def test_indirect_executable_import(self):
        self.write('Bridge.lean', 'import\n  FormLang.Experiments.Pilot\n')
        self.assertIn('Ship.Main -> Bridge -> FormLang.Experiments.Pilot', self.gate(1))

    def test_library_root_namespace_module(self):
        self.write('Production.lean', 'import FormLang.Experiments\n')
        self.write('FormLang/Experiments.lean', '')
        self.assertIn('Production -> FormLang.Experiments', self.gate(1))

    def test_missing_dependency(self):
        self.write('Bridge.lean', 'import Missing\n')
        self.gate(2)


if __name__ == '__main__':
    unittest.main()
