"""Check real entry and compiled window bodies without running the publisher."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class CompiledControls(unittest.TestCase):
    def test_pgbytes_sites(self):
        # The outer userOk guard must skip pgBytes for modes above one.
        (self.work / 'BcGuard.form').write_text(
            'import WindowCode\n\ntheorem bcInvalid :\n'
            '    Eq NList (seBytes ewOp8043) (cons ib77 (cons ib22 nil)) :=\n'
            '  refl NList (cons ib77 (cons ib22 nil))\n')
        self.pair('BcGuard', 'bcInvalid', 'ewOp8043', 'ib22', 'ib00')

        # Pin rel32 bytes independently of target lookup and address arithmetic.
        for site, encoding, old, new in (
            (7847, '0f 84 1b 03 00 00', 'ib1b', 'ib1c'),  # empty -> success
            (7850, 'e8 c0 de ff ff', 'ibc0', 'ibc1'),  # CALL pgLimit
            (7855, '0f 84 ff 02 00 00', 'ib02', 'ib03'),  # zero endpoint -> refusal
        ):
            with self.subTest(site=site):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                proof = f'bcBytes{site}'
                (self.work / 'BcControl.form').write_text(
                    f'import ByteText\n\ntheorem {proof} :\n'
                    f'    Eq NList (seBytes bnOp{site}) {expected} :=\n'
                    f'  refl NList {expected}\n')
                self.pair('BcControl', proof, f'bnOp{site}', old, new)

    def test_pgbytes_body(self):
        for module, proof, owner, old, new in (
            ('Sites', 'bnField7844', 'bnOp7844', 'ibe8', 'ib70'),  # length
            ('Sites', 'bnField7848', 'bnOp7848', 'ibf8', 'ibe8'),  # address
            ('Sites', 'bnField7849', 'bnOp7849', 'ibe8', 'ib70'),  # count
            ('Sites', 'bnField7851', 'bnOp7851', 'ibd8', 'ib70'),  # spill
            ('Sites', 'bnField7852', 'bnOp7852', 'ibd8', 'ib70'),  # endpoint reload
            ('Sites', 'bnField8028', 'bnOp8028', 'ib01', 'ib00'),  # success
            ('Sites', 'bnField8031', 'bnOp8031', 'ib70 ib00', 'ib70 ib01'),  # refusal
            ('Invoke', 'bqInvoke', 'bqSetup', 'four a', 'four n'),
            ('Invoke', 'bqInvoke', 'bqSetup', 'three n', 'three a'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'ip (succ pc)', 'ip pc'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'eoBase r', 'r seven'),
            ('Invoke', 'bqInvoke', 'eoInvoke', 'seven (eoBase r)', 'eight (eoBase r)'),
            ('Restores', 'bqrFinish', 'eoOut', 'eight old', 'zero old'),
            ('Sites', 'bnField7845', 'bnOp7845', 'ib70 ib00', 'ib70 ib01'),  # zero length
            ('Sites', 'bnField7853', 'bnOp7853', 'ib70 ib00', 'ib70 ib01'),  # zero endpoint
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('Byte' + module, proof, owner, old, new)

    def test_limit_sites(self):
        # Observe bytes before address arithmetic or sign extension can consume fuel.
        for site, encoding, old, new in (
            (5915, '48 c7 c1 00 00 40 00', 'ib40', 'ib00'),  # floor
            (5919, '48 b9 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # top
            (5926, '48 b8 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # capacity
            (5922, '48 8b 45 f0', 'ibf0', 'ib20'),  # count
            (5933, '48 8b 4d e8', 'ibe8', 'ib20'),  # remaining room
            (5934, '48 39 c8', 'ib39', 'ib01'),  # CMP -> ADD in se_D
            (5937, '48 8b 4d f0', 'ibf0', 'ib20'),  # endpoint addend
            (5943, '48 c7 c0 00 00 00 00', 'ib20 ib00', 'ib20 ib01'),
            # Redirect each refusal edge independently.
            (5917, '72 60', 'ib60', 'ib00'),
            (5921, '73 4d', 'ib4d', 'ib00'),
            (5925, '74 3d', 'ib3d', 'ib00'),
            (5935, '77 15', 'ib15', 'ib00'),
        ):
            with self.subTest(site=site):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                proof = f'lcBytes{site}'
                (self.work / 'LcControl.form').write_text(
                    f'import PathSites\n\ntheorem {proof} :\n'
                    f'    Eq NList (seBytes pjOp{site}) {expected} :=\n'
                    f'  refl NList {expected}\n')
                owner = 'se_D' if site == 5934 else f'pjOp{site}'
                self.pair('LcControl', proof, owner, old, new)

    def test_limit_source(self):
        # Keep literals and operations abstract to expose operand swaps directly.
        (self.work / 'LcSource.form').write_text('''import PathMeaning

theorem lcSource (lit : W64 -> Av) (ret : Av -> Ar)
    (eq lt : Av -> Av -> Ar -> Ar -> Ar) (plus sat : Av -> Av -> Av)
    (rd : Av -> Av -> (Av -> Ar) -> Ar) (wr : Av -> Av -> Av -> Ar -> Ar) (a n : Av) (s : AvMem) :
    Eq Bit (arRun (P_pgLimit Av Ar lit ret eq lt plus sat plus plus plus plus plus plus plus
      rd rd rd rd rd rd wr wr wr wr a n) s)
      (arRun (lt a (lit 0x400000) (ret (lit 0x0))
        (lt a (lit 0x800000000000)
          (eq n (lit 0x0) (ret (lit 0x0))
            (lt (sat (lit 0x800000000000) a) n (ret (lit 0x0)) (ret (plus a n))))
          (ret (lit 0x0)))) s) :=
  refl Bit (arRun (P_pgLimit Av Ar lit ret eq lt plus sat plus plus plus plus plus plus plus
    rd rd rd rd rd rd wr wr wr wr a n) s)
''')
        for old, new in (('eq count', 'eq va'), ('va) count (ret', 'va) va (ret'),
                         ('plus va count', 'plus va va')):
            with self.subTest(site=old):
                self.pair('LcSource', 'lcSource', 'P_pgLimit', old, new)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        kernel = ROOT / 'scripts/kernel'
        access = kernel / 'access'
        for directory in (ROOT / 'FormLang', kernel, access):
            for path in directory.glob('*.form'):
                shutil.copyfile(path, self.work / path.name)
        self.cut = (access / 'Cut.awk').read_text()

    def pair(self, module, proof, owner, old, new):
        # Retain the transitive bodies, without unrelated ELF header roots.
        cut = self.cut.replace('visit("InstalledKernel")', f'visit("{module}")')
        cut = '\n'.join(line for line in cut.splitlines() if 'need["geHeaders"]' not in line)
        for page in self.work.glob('BodySlice*.form'):
            page.unlink()
        imports = subprocess.check_output(['awk', '-v', 'root=kernel', '-v',
                                           'required=' + proof, cut], cwd=self.work, text=True)
        root = self.work / 'Control.form'
        root.write_text(imports)

        def check():
            return subprocess.run([ROOT / 'form', '--check', root.name], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=30)

        clean = check()
        self.assertEqual(clean.returncode, 0, clean.stdout)
        self.assertIn(f'checked {proof} by term', clean.stdout)
        # Change just the implementation declaration in this freshly sliced closure.
        [(page, line)] = [(page, line) for page in self.work.glob('BodySlice*.form')
                          for line in re.split(r'(?m)(?=^(?:def|theorem) )', page.read_text())
                          if line.startswith(f'def {owner} ')]
        self.assertEqual(line.count(old), 1, line)
        page.write_text(page.read_text().replace(line, line.replace(old, new)))
        bad = check()
        self.assertEqual(bad.returncode, 1, bad.stdout)
        self.assertNotRegex(bad.stdout.lower(), 'exhaust|budget|out of fuel|overflow|limit exceeded')
        self.assertIn(f'declaration {proof} failed type checking', bad.stdout)

    def test_entry(self):
        for site, old, new in (
            (42, 'ibe0', 'ibd8'),  # CR4 ModRM
            (54, 'ib25', 'ib24'),  # far jump
            (77, 'me_b', 'me_d'),  # gate store width
            (84, 'ibe5', 'ibe4'),  # loop displacement
        ):
            with self.subTest(site=site):
                self.pair('EntrySites', f'esTy{site}', f'ee{site}', old, new)

    def test_stack_destination(self):
        self.pair('EntryPaging', 'epStack', 'eeStack', 'upd r seven', 'upd r zero')

    def test_idt_destination(self):
        self.pair('EntryRound', 'err77', 'ee77', 'eePut r w (r four)', 'eePut r w (r zero)')

    def test_window_entry(self):
        for name, old, new in (('Pages', '0x8553', '0x8554'), ('Ok', '0x88ac', '0x88ad')):
            with self.subTest(window=name):
                self.pair('WindowAddress', 'ewaSlice' + name, 'EwTargets', old, new)

    def test_window_operands(self):
        for site, old, new in (
            (7837, 'ib70', 'ib60'),  # pgBytes prologue
            (8034, 'ib20', 'ib30'),  # userOk prologue
            (8036, 'se_zByte ib20', 'se_zByte ib28'),  # actual FRAME imm8
            (8040, 'ibe8', 'ibf0'),  # load operand
            (8041, 'ib01', 'ib02'),  # comparison immediate
            (8050, 'ibe0', 'ibe8'),  # result reload
            (8052, 'se_y ib20 so_y me_t (refl SoOp so_y) (refl MeTag me_t)',
             'se_O ib20 so_O me_l (refl SoOp so_O) (refl MeTag me_l)'),  # RET -> LEAVE
        ):
            with self.subTest(site=site):
                self.pair('WindowSites', f'esSmall{site}', f'ewOp{site}', old, new)

    def test_window_edges(self):
        self.pair('WindowBranches', 'ewbJmpRead', 'ewOp8043', 'ib22', 'ib23')
        self.pair('WindowBranches', 'ewbCallRead', 'ewOp8048', 'ib6b', 'ib6c')

    def test_decode_laws(self):
        for proof, owner, old, new in (
            ('dl_A', 'dcLeafA', 'ib01', 'ib00'),
            ('dl_B', 'se_B', 'ib21', 'ib20'),
            ('dl_vAlign7', 'dcLeafvAlign7', 'ib00 nil', 'ib01 nil'),
            ('dl_HNear', 'dcLeafHNear', 'so_H', 'so_I'),
            ('dl_zByte', 'dcLeafzByte', 'seValue (encS8 a)', 'seValue zero'),
            ('dl_zWord', 'dcLeafzWord', '(cons d nil)', 'nil'),
            ('dl_TWide', 'dcLeafTWide', 'g h))', 'g g))'),
            ('dl_A', 'dcNode4801', 'dcLeafA', 'dcReject'),
        ):
            with self.subTest(owner=owner):
                self.pair('DecodeLaws', proof, owner, old, new)

    def test_decode_ram(self):
        for module, proof, owner, old, new in (
            ('DecodeLook', 'dmPrefix', 'gbRead', 'r (succ x)', 'r x'),
            ('DecodeSlot', 'dmOne', 'dmStep', 'dmPort tag', 'dmPort me_i'),
            ('DecodeRebuild', 'dmRecover', 'dmMap', 'dmStep s tail', 'tail'),
            ('DecodeSlot', 'dmOne', 'dmRead', 'dmAdd (seRaw tag (gbRead b n m)) tail b', 'tail b'),
            ('DecodeRun', 'ddOne', 'ddMachine', 'siMachine b (d b c)', 'siMachine b (d zero c)'),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, old, new)


    def test_pure_assembly(self):
        for module, proof, owner, old, new in (
            ('PureCharge', 'vpFeed', 'vpKeep', 'x k', 'k x'),
            ('PureCharge', 'vpCorrect', 'vpCost', 'next (vpKeep', 'k (vpKeep'),
            ('PureCharge', 'vpAgain', 'vpSet', 'vpKeep o k x', 'vpKeep o x k'),
            ('PureRestore', 'vpBodyOk', 'vpBody', 'vpHead more', 'zero'),
            ('PureBoot', 'vpPort', 'vpBoot', 'tail r zero', 'tail zero zero'),
            ('PureJoin', 'vpSingle', 'VpPiece', 'add n sites', 'add n n'),
            ('PureWords', 'vrCost320', 'encDigit', 'mul encRadix hi', 'mul encRadix zero'),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, old, new)

    def test_pure_physical(self):
        # Decode from the tree root, leaving the subsequent bytes arbitrary.
        for proof, byte, site, owner, old, new in (
            ('pxCli', 'ibfa', 'seRaw me_K', 'vrOpfa', 'me_K', 'me_i'),
            ('pxNop', 'ib90', 'seOrd so_v (seValue zero) zero', 'vrOp90', 'ib90', 'ibfa'),
        ):
            with self.subTest(owner=owner):
                expected = f'({site} (cons {byte} nil))'
                (self.work / 'PxControl.form').write_text(
                    f'import PureTree\n\ntheorem {proof} (l : NList) :\n'
                    f'    Eq SeSite (vrDecode zero (cons {byte} l)) {expected} :=\n'
                    f'  refl SeSite {expected}\n')
                self.pair('PxControl', proof, owner, old, new)

    def test_scope_scan(self):
        (self.work / 'ScControl.form').write_text(
            'import ScopeBase\n\n'
            'theorem scRefuse (s : SpStep) (c : SpConfig) :\n'
            '    Eq Nat (vsScan s (fun (x : SpConfig) => no) one c) zero :=\n'
            '  refl Nat zero\n')
        self.pair('ScControl', 'scRefuse', 'vsScan', 'one))) zero', 'one))) one')

    def test_scope_contracts(self):
        for module, proof, owner, old, new in (
            ('Index', 'vsmStep', 'vsScan', 'gvAfter s c one', 'gvAfter s c zero'),
            ('Views', 'vsViews', 'vsProbe', 'dev irq send',
             'dev (fun (x : SpConfig) => no) send'),
            ('Views', 'vsViews', 'vsProbe', 'd b c', 'd zero c'),
            ('Index', 'vsmStep', 'VsLeast', 'gvAfter s c j', 'gvAfter s c n'),
            ('Pair', 'vsEqual', 'VsEqual', 'gvAfter t e i', 'gvAfter t e n'),
            ('Keep', 'vsTraces', 'VsTraces', 'spRun t i c', 'spRun t j c'),
            ('Keep', 'vsLoaded', 'VsLoaded', 'd b x', 'd b c'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('Scope' + module, proof, owner, old, new)

if __name__ == '__main__':
    unittest.main()
