"""End-to-end release gate controls in a temporary, isolated fixture package."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ReleaseGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.repo = Path(temp.name)
        for file in ('lean-toolchain', 'FormLang/Runtime.lean', 'scripts/check-runtime-release.py'):
            dest = cls.repo / file
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(ROOT / file, dest)
        (cls.repo / 'lakefile.toml').write_text('name = "fixture"\n[[lean_lib]]\nname = "FormLang"\n')
        (cls.repo / 'FormLang/Fixture.lean').write_text('''import FormLang.Runtime
namespace FormLang.Fixture
open Runtime
-- Toy cost objective for a checker test only, not a target hardware profile.
def base : Profile := ⟨Bool, ⟨true⟩, fun a => a.length = 3, fun i a => if i then a.length else 2*a.length⟩
def otherProfile : Profile := ⟨Bool, ⟨true⟩, fun _ => True, fun _ _ => 0⟩
theorem singleWorld : Pointwise base [0,128,255] := by
  intro i
  change Bool at i
  refine ⟨rfl, ?_⟩
  intro other h
  change other.length = 3 at h
  change (if i then 3 else 2*3) ≤ (if i then other.length else 2*other.length)
  rw [h]; exact Nat.le_refl _
def p : HardwareContract := ⟨Bool, fun _ => True, ⟨true,trivial⟩, fun _ => base⟩
def q : HardwareContract := ⟨Bool, fun _ => True, ⟨true,trivial⟩, fun w => if w then base else otherProfile⟩
theorem good : Guaranteed p [0,128,255] := fun _ _ => singleWorld
theorem one : Certificate (base.atCase true) [0,128,255] := singleWorld true
axiom hole : Guaranteed p [0,128,255]
theorem bad : Guaranteed p [0,128,255] := hole
theorem unfinished : Guaranteed p [0,128,255] := by sorry
end FormLang.Fixture
''')

    def check(self, ok, data=b'\x00\x80\xff', policy='p', cert='good'):
        file = self.repo / 'artifact.bin'
        file.write_bytes(data)
        proc = subprocess.run([sys.executable, self.repo / 'scripts/check-runtime-release.py', file,
                               '--policy', 'FormLang.Fixture.' + policy,
                               '--certificate', 'FormLang.Fixture.' + cert],
                              capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode == 0, ok, proc.stdout + proc.stderr)
        self.assertEqual(file.read_bytes(), data)

    def test_controls(self):
        self.check(True)
        for kwargs in [dict(data=b'\x00\x81\xff'), dict(data=b'\x00\x80\xff\x00'),
                       dict(policy='q'), dict(policy='unknown'), dict(cert='absent'),
                       dict(cert='one'), dict(cert='singleWorld'), dict(cert='bad'), dict(cert='unfinished'), dict(policy='p\n#exit')]:
            with self.subTest(**kwargs):
                self.check(False, **kwargs)


if __name__ == '__main__':
    unittest.main()
