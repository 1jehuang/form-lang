"""Scoped v2 negative controls for the test-only high panel supplier."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

if __package__:
    from . import efi_kernel, panel_efi
    from .test_efi_kernel import closure
else:
    import efi_kernel
    import panel_efi
    from test_efi_kernel import closure


class PanelAdmission(unittest.TestCase):
    def test_separate_profile(self):
        k = panel_efi._copy()
        self.assertNotEqual(k.PROFILE, efi_kernel.PROFILE)
        self.assertNotEqual(k.APPROVAL, efi_kernel.APPROVAL)
        self.assertNotEqual(k.WORK['EfiProfile'], efi_kernel.WORK['EfiProfile'])
        self.assertEqual(k.MODULES[:-2], efi_kernel.MODULES)
        self.assertTrue(set(k.MODULES[-2:]).isdisjoint(efi_kernel.MODULES))
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = panel_efi._stage(Path(tmp))
            k._inputs(root)
            with self.assertRaisesRegex(ValueError, 'review EFI architecture'):
                efi_kernel._inputs(root)
            # Refreshing the ordinary source digest is not a new approval.
            k.APPROVAL = efi_kernel.APPROVAL
            with self.assertRaisesRegex(ValueError, 'unexpected EFI contract'):
                k._inputs(root)

    def test_perturbations(self):
        cases = [
            ('WallAttach', 'ArchFlow_wallPick', 'if dev != 9', 'if dev != 8'),
            ('WallAttach', 'ArchFlow_wallPick', 'x != 0x00051b36', 'x != 0x00041b36'),
            ('WallAttach', 'ArchFlow_wallPick', 'x != 128', 'x != 127'),
            ('WallAttach', 'ArchFlow_wallAttach', 'if x < 40', 'if x < 39'),
            ('WallAttach', 'ArchFlow_wallAttach_scan', 'chosen 2 512', 'chosen 2 1536'),
            ('WallAttach', 'ArchFlow_wallAttach_scan', 'x = x & 6', 'x = x & 2'),
            ('WallMode', 'ArchFlow_wallMode', '0x8000000000 24', '0x800000000 24'),
            ('WallMode', 'ArchFlow_efiWall', 'if base > 0x80000000', 'if base > 0xb4000000'),
            ('WallMode', 'ArchFlow_efiWall', 'if x < 328', 'if x < 327'),
            ('WallMode', 'ArchFlow_efiWall', 'free mode 0 0 0 0', 'free base 0 0 0 0'),
            ('WallMode', 'wallExact', 'store32 info 3072 32', 'store32 info 2880 32'),
        ]
        k = panel_efi._copy()
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = panel_efi._stage(Path(tmp)).resolve()
            d = root / 'scripts/kernel'
            profile = d / 'EfiProfile.form'
            for mod, goal, old, new in cases:
                with self.subTest(goal=goal, old=old):
                    impl = d / (mod + '.form')
                    plan = d / (mod + 'Plan.form')
                    original = {p: p.read_bytes() for p in (impl, plan, profile)}
                    pin = closure(d, mod).encode()
                    try:
                        impl.write_bytes(panel_efi._one(original[impl], old.encode(), new.encode()))
                        if goal == 'wallExact':
                            # Change both the producer and its flow plan. Only
                            # the independent mode law should catch this one.
                            plan.write_bytes(panel_efi._one(original[plan],
                                b'let pitch := d p (lit 0x20) (lit 0xc00)',
                                b'let pitch := d p (lit 0x20) (lit 0xb40)'))
                        updated = closure(d, mod).encode()
                        self.assertNotEqual(updated, pin)
                        profile.write_bytes(panel_efi._one(original[profile], pin, updated))
                        arg = f'2:{k.digest(profile.read_bytes())}:{k.APPROVAL} ' + ' '.join(k.MODULES)
                        res = subprocess.run([root / 'form', '--assembly', '--architecture', arg,
                                              impl, 'test.s'], cwd=d, capture_output=True, timeout=60)
                        self.assertNotEqual(res.returncode, 0)
                        self.assertFalse((d / 'test.s').exists())
                        self.assertIn((goal + ' failed type checking').encode(), res.stderr + res.stdout)
                    finally:
                        for path, body in original.items():
                            path.write_bytes(body)
            k._inputs(root)


if __name__ == '__main__':
    unittest.main()
