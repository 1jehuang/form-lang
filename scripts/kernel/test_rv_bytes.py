"""Static scalar ELF and mixed RV64 payload admission. Run from repo root. Never execute candidates."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


MACHINE = Path('scripts/kernel/machine')
PROOF = 'machine proof rejected: scalar RV64'
INPUT = 'RV input: '
TEXT = 20480
# Unverified source for ISA coverage only. Both branch forms go back and to end.
RAW = """A 12
0 26 18446744073709551615 0
0 1 18364758544493064720 0
1 1 1 26
2 26 1 26
3 1 1 0
4 26 26 0
5 0 0 0
6 1 0 2
6 26 1 8
6 1 0 3
7 1 10 0
7 0 1 0
"""


def flip(data, offset, mask=1):
    changed = bytearray(data)
    changed[offset] ^= mask
    return changed


class RVBytes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.env = dict(os.environ, TMPDIR=tmp.name)
        self.rows, self.obj = self.d/'leaf.rows', self.d/'leaf.elf'

    def emit(self, src, *, unverified=False, positive=True):
        flags = ['--unverified'] if unverified else []
        for kind, path in [('form', self.rows), ('elf', self.obj)]:
            subprocess.run(['./form', *flags, '--kind', kind, src, path], check=True,
                           stdout=subprocess.DEVNULL, timeout=60, env=self.env)
        self.wire, self.elf = self.rows.read_bytes(), self.obj.read_bytes()
        if positive:
            self.check(None)

    def check(self, error=PROOF, *, wire=None, elf=None, machine=MACHINE):
        self.rows.write_bytes(self.wire if wire is None else wire)
        self.obj.write_bytes(self.elf if elf is None else elf)
        p = subprocess.run(['bash', machine/'check.sh', './form', 'rv64', self.rows, self.obj],
                           capture_output=True, text=True, timeout=180, env=self.env)
        if error is None:
            expected = f'Form: checked scalar RV64, {len(self.wire)//32} rows\n'
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, expected, ''))
        else:
            self.assertEqual((p.returncode, p.stdout), (1, ''), p.stderr)
            self.assertEqual(p.stderr.partition('\n')[0], error)
        return p.stderr

    def test_startup(self):
        self.check_mutations({
            'RvEntryCsr': [('write op lo hi x h', 'write op hi lo x h', 'rbProgram')],
            'RvEntryBits': [('rvOrd5 b1f b00', 'rvOrd5 b1e b00', 'rbMakePmpCfg')],
            'RvEntryZero': [('rvI b13 b00 d b00 b00 b00', 'rvI b13 b00 d b00 b01 b00', 'rbWzOne')],
            'RvEntryReturn': [
                ('(rvLit W M R e xZero) epc)', 'tp epc)', 'rbHandoffChecked'),
                ('(rvLit W M R e xZero) epc)', '(rvLit W M R e xZero) gp)', 'rbHandoffChecked'),
            ],
        })

    def test_monitor(self):
        self.check_mutations({
            'MonitorDrain': [
                ('flag W stop pc', 'flag W pc stop', 'mtDrain'),
                ('(xJoin o u)', '(xJoin u o)', 'mtDrain'),
            ],
            'MonitorLetters': [
                ('MTLabel (x1 b3d)', 'MTLabel (x1 b3a)', 'mtEqualsLabel'),
            ],
            'MonitorKeepExtra': [
                ('mtRam W M d a3) (after (mtPut', 'mtRam W M d a4) (after (mtPut', 'mtKeepExtra'),
                ('closed m a3 (mtLow W M d a5)', 'closed m a3 (mtLow W M d a4)', 'mtKeepExtra'),
                ('MTPre W M keep after m (mtRegs W t0 t1 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7) o :=',
                 'MTPre W M keep after m (mtRegs W t0 t1 s0 s1 a0 a1 a2 a3 a4 a5 a6 a6) o :=', 'mtExtraPack'),
            ],
            'MonitorBranch': [
                ('x8 bf4 bff', 'x8 bf0 bff', 'mtSendOff'),
                ('mtB b01 b08', 'mtB b00 b08', 'mtMoreCode'),
            ],
        })

    def check_mutations(self, cases):
        for path in MACHINE.glob('*.form'):
            shutil.copy(path, self.d)

        def check(root):
            return subprocess.run(['./form', '--check', root], env=self.env,
                                  capture_output=True, text=True, timeout=120)

        for module, mutations in cases.items():
            root = self.d/(module+'.form')
            source = root.read_text()
            good = check(root)
            self.assertEqual(good.returncode, 0, good.stderr)
            for old, new, theorem in mutations:
                with self.subTest(module=module, replacement=new):
                    self.assertEqual(source.count(old), 1)
                    try:
                        root.write_text(source.replace(old, new))
                        bad = check(root)
                    finally:
                        root.write_text(source)
                    self.assertEqual(bad.returncode, 1, bad.stderr)
                    self.assertRegex(bad.stderr.strip(),
                                     rf'\A{re.escape(str(root))}:[1-9][0-9]*: '
                                     rf'declaration {re.escape(theorem)} failed type checking\Z')

    def test_mixed_execution(self):
        self.check_mutations({
            'MixedPriceConfig': [('(x4 b01 b01 b01 b01)', '(x3 b01 b01 b01)', 'mpConfigFour')],
            'RvPrice': [('k (rpPlus rpOne n) (rpPlus d t)',
                         'k (rpPlus rpOne n) (rpPlus rpOne (rpPlus d t))', 'rpTransfer')],
            'MixedDenied': [
                ('first (lt x ra)', 'first (lt ra x)', 'mvDenied'),
            ],
            'MixedAllowed': [
                ('dest := next trap', 'dest := next j', 'mvAllowed'),
            ],
            'MixedInstall': [
                ('rvIVal bfd b0f', 'rvIVal bfc b0f', 'mvInstall'),
            ],
            'MixedUsed': [
                ('MVHit (mvGrow f i) i', 'MVHit f i', 'mvHere'),
            ],
            'MixedVector': [
                ('mvMove d a W', 'mvMove a d W', 'mvMoveCase'),
                ('mvDoBinary op', 'mvDoBinary b00', 'mvPairCase'),
            ],
            'MixedScalar': [
                ('a q v pc;', 'a q v (loc i);', 'mvScalarCase'),
            ],
            'MixedPreserve': [
                ('put b d2 (mvLane2 W q)', 'put b d2 (mvLane1 W q)', 'mvSafeStore'),
                ('safe c d3 (mvLane3 W q) h3', 'safe c d2 (mvLane3 W q) h2', 'mvSafeStore'),
            ],
            'MixedFollow': [
                ('stops m r v (loc a)', 'stops m r v (loc c)', 'mvFollow'),
            ],
        })

    def snapshot(self):
        root = self.d/MACHINE
        root.mkdir(parents=True)
        for pattern in ('*.form', '*.awk', 'check.sh'):
            for path in MACHINE.glob(pattern):
                shutil.copy(path, root)
        (self.d/'bootstrap').mkdir()
        shutil.copy('bootstrap/host.txt', self.d/'bootstrap')
        return root

    def test_mixed_link(self):
        root = self.snapshot()

        def run():
            return subprocess.run(['bash', root/'check.sh', './form', 'rvv'],
                                  capture_output=True, text=True, timeout=240, env=self.env)

        ok = run()
        self.assertEqual((ok.returncode, ok.stdout, ok.stderr),
                         (0, 'Form: checked mixed RV64, 21 rows, 216 payload bytes\n', ''))
        cases = [
            # Change the actual proposed vadd into a vsub. First only
            # change its encoding, then change the compact row, tag and
            # proposal together. The latter can fail only at @image.
            ('MixedQuote.awk', '    mvSetup()', '    E[pos[8]+3]+=8; mvSetup()', 'part8'),
            ('MixedQuote.awk', '    mvSetup()',
             '    op[8]=23; S[8*32]=23; E[pos[8]+3]+=8; mvSetup()', 'compactRows'),
            ('MixedRaw.form', 'rvOpPack h g f e d c b a', 'rvOpPack h g f e d c a b', 'emittedBytes'),
            ('MixedQuote.awk', '    mvSetup()', '    E[pos[20]+1]++; mvSetup()', 'part20'),
            ('check.sh', 'theorem compilerVerified :', 'theorem absent :', None),
            ('check.sh', 'theorem compilerPriced :', 'theorem absent :', None),
            ('VectorBatch.form', 'c = c - b', 'c = c + b', 'exact_batch'),
        ]
        for name, old, new, theorem in cases:
            with self.subTest(file=name, failure=theorem):
                path = root/name
                original = path.read_text()
                self.assertEqual(original.count(old), 1)
                try:
                    edited = original.replace(old, new)
                    if old == 'theorem compilerVerified :':
                        # Keep the dependent price proof well typed, without
                        # renaming the required marker in the gate itself.
                        use = '(mvBytes @payload) compilerVerified'
                        self.assertEqual(edited.count(use), 1)
                        edited = edited.replace(use, '(mvBytes @payload) absent')
                    path.write_text(edited)
                    bad = run()
                finally:
                    path.write_text(original)
                self.assertEqual((bad.returncode, bad.stdout), (1, ''), bad.stderr)
                if theorem:
                    self.assertIn(f'declaration {theorem} failed type checking', bad.stderr)
                else:
                    self.assertIn('incomplete RVV proof: ' + old.split()[1], bad.stderr)

        # An admitted payload is not authorization to publish a vector ELF.
        blocked = subprocess.run(['./form', '--kind', 'elf', root/'VectorBatch.form', self.obj],
                                 capture_output=True, text=True, timeout=60, env=self.env)
        self.assertEqual(blocked.returncode, 1)
        self.assertIn('expected an exact scalar ELF', blocked.stderr)
        self.assertFalse(self.obj.exists())

    def test_entry_link(self):
        self.emit('FormLang/KernelReset.form', positive=False)
        root = self.snapshot()
        # Change the quote *after* the trusted envelope check, so neither
        # the template pin nor a short file can account for rejection.
        quote = root/'RvQuote.awk'
        original = quote.read_text()
        for offset, theorem in ((24, 'headerLinked'), (4096+239, 'entryLinked'),
                                (6144+799, 'monitorLinked')):
            with self.subTest(offset=offset):
                before = '    rvEntry()'
                self.assertEqual(original.count(before), 2)
                quote.write_text(original.replace(before, f'    E[{offset}]++; rvEntry()'))
                self.assertIn(f'declaration {theorem} failed type checking', self.check(machine=root))
        quote.write_text(original.replace('payloadStarted', 'omitted'))
        self.check('incomplete RV64 proof: payloadStarted', machine=root)
        quote.write_text(original)
        for stem, name in [('RvPrice', 'rvPriceChecked'), ('RvFromReset', 'rbFromReset'),
                           ('MonitorExecution', 'mtChecked'), ('MonitorFile', 'mtVerify')]:
            proof = root/f'{stem}.form'
            decl = proof.read_text()
            self.assertEqual(decl.count(f'theorem {name} '), 1)
            proof.write_text(decl.replace(f'theorem {name} ', 'theorem omitted '))
            self.check(f'incomplete RV64 proof: {name}', machine=root)
            proof.write_text(decl)

        # An invalid second member must not release even the first report.
        other = self.d/'second.elf'
        other.write_bytes(flip(self.elf, 4096))
        result = subprocess.run(['bash', MACHINE/'check.sh', './form', 'rv64', self.rows,
                                 self.obj, self.rows, other], capture_output=True,
                                text=True, timeout=120, env=self.env)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (1, '', INPUT+'scalar ELF mismatch at word 1024\n'))

    def test_reset(self):
        self.emit('FormLang/KernelReset.form')
        for word in (0, 1024, 1536, 4112):
            self.check(INPUT+f'scalar ELF mismatch at word {word}', elf=flip(self.elf, word*4))
        self.check(INPUT+'missing terminal ECALL', elf=flip(self.elf, -4))
        self.check(INPUT+'invalid scalar ELF size', elf=self.elf[:-1])
        self.check(INPUT+'invalid scalar program length', wire=self.wire[:-1])

    def test_cross_range(self):
        # One branch crosses the partition in each direction. The
        # reference is still a static fixture, not verified source.
        src = self.d/'Across.form'
        src.write_text('A 50\n7 0 49 0\n' + '5 0 0 0\n'*48 + '7 1 49 0\n')
        self.emit(src, unverified=True)
        # Both changed destinations are legal row numbers, but no longer
        # agree with the signed byte offsets in the respective ranges.
        self.check(wire=flip(self.wire, 16))
        self.check(wire=flip(self.wire, 49*32+16))

    def test_unverified_scalar(self):
        src = self.d/'Raw.form'
        src.write_text(RAW)
        self.emit(src, unverified=True)
        self.check(INPUT+'invalid ISA register', wire=flip(self.wire, 8))
        self.check(INPUT+'branch outside body', wire=flip(self.wire, 8*32+24))
        self.check(wire=flip(self.wire, 23))  # high literal byte
        self.check(wire=flip(self.wire, 2*32+8))  # legal destination
        self.check(elf=flip(self.elf, TEXT+3))  # immediate
        # Last six words before ECALL: SFENCE.VMA, three BEQs and two JALs.
        self.assertEqual(self.elf[-28:-24], bytes.fromhex('73000012'))
        self.check(elf=flip(self.elf, -28))
        for offset in range(-24, -4, 4):
            with self.subTest(offset=offset):
                self.check(elf=flip(self.elf, offset+3, 128))  # displacement sign

        # Change only the decoder's SFENCE.VMA encoding, not its proof.
        root = self.snapshot()
        isa = root/'RvIsa.form'
        text = isa.read_text()
        rule = 'RVInsn (x4 b73 b00 b00 b12) rvDo_fence'
        self.assertEqual(text.count(rule), 1)
        isa.write_text(text.replace(rule, rule.replace('b12', 'b13')))
        self.assertIn('declaration rvFenceChecked failed type checking', self.check(machine=root))


if __name__ == '__main__':
    unittest.main()
