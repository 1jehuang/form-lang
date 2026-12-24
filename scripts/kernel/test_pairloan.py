"""Repin coherent socketpair loan faults against unchanged trace laws."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class PairLoan(unittest.TestCase):
    def test_native(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('PairLoan', 'Local'):
                result = subprocess.run([FORM, '--assembly', name + '.form', root / (name + '.s')],
                                        cwd=HERE, capture_output=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
            # Link only the checked localStop and localShutdown, not unrelated kernel calls.
            local = (root / 'Local.s').read_text()
            start = local.index('.globl localStop\n')
            end = local.index('.globl localClose\n', start)
            (root / 'shutdown.s').write_text('.text\n' + local[start:end])
            probe = r'''
#include <stdint.h>
typedef uintptr_t W;
extern W fk_2_loanTake(W *, W *), fk_2_loanDrop(W *, W), fk_2_loanAllow(W *, W *);
extern W fk_1_loanCarrier(W *);
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    enum { R = 2048/8, H = 131080/8, D = H+1 };
    static W own[R+D+1], box[R+D+1], p[8], q[8], d[5];
    W *r = own + R;
    CHECK(!fk_2_loanTake(d, box) && !fk_2_loanDrop(d, 0));
    p[0] = (W)q; p[2] = p[6] = 1; p[7] = (W)r;
    d[1] = (W)p; d[3] = 9; d[4] = 2;
    CHECK(fk_2_loanAllow(d, own) == (W)-95);
    own[0] = 1;
    CHECK(fk_2_loanAllow(d, box) == (W)-95);
    own[0] = 0;
    CHECK(fk_2_loanAllow(d, box) == (W)d && fk_1_loanCarrier(r) == 1);
    CHECK(!fk_2_loanTake(d, box) && r[H] == 1 && r[D] == (W)d);
    CHECK(!fk_1_loanCarrier(r));
    d[4] = 1;
    CHECK(fk_1_loanCarrier(r) == 1);
    d[4] = 2;
    CHECK(!fk_2_loanTake(d, box) && r[H] == 2 && !r[D] && !fk_1_loanCarrier(r));
    d[4] = 1;
    CHECK(!fk_2_loanDrop(d, 1) && r[H] == 1 && !r[D] && !fk_1_loanCarrier(r));
    CHECK(!fk_2_loanDrop(d, 1) && !r[H] && !p[3]);
    box[R+H] = 1;
    CHECK(!fk_2_loanTake(d, box) && r[H] == 1 && !r[D] && !fk_1_loanCarrier(r));
    CHECK(!fk_2_loanDrop(d, 1) && !r[H]);
    box[R+H] = 0;
    CHECK(!fk_2_loanTake(d, box) && r[D] == (W)d);
    CHECK(!fk_2_loanDrop(d, 1) && !r[D] && !p[3] && p[2] && p[6]);
    CHECK(!fk_2_loanTake(d, box) && r[D] == (W)d);
    d[4] = 0;
    CHECK(fk_2_loanDrop(d, 0) == (W)own && !r[H] && !r[D]);
    CHECK(p[3] == 3 && q[3] == 3 && !p[2] && !p[6]);
    return 0;
}
'''
            subprocess.run(['cc', '-Wl,-z,noexecstack', 'PairLoan.s', 'shutdown.s', '-x', 'c', '-',
                            '-o', 'probe'], input=probe, text=True, cwd=root, check=True,
                           env=dict(os.environ, TMPDIR=tmp), timeout=30)
            subprocess.run([root / 'probe'], cwd=root, check=True, timeout=5)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PairLoan', 'PairLoanFlow', 'PairLoanLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            frame = root / 'frame'
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PairLoan.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for name, old, new, term, replacement in (
                ('Allow', 'own - 2048', 'own - 1024', '0x800', '0x400'),
                ('Allow', 'own == box', 'own == d', 'eq own box', 'eq own d'),
                ('Allow', 'load64 own 0', 'load64 own 8', 'own (lit 0x0)', 'own (lit 0x8)'),
                ('Allow', 'own == 0', 'own == 1', 'count (lit 0x0)', 'count (lit 0x1)'),
                ('Allow', '0 -% 95', '0 -% 94', '0x5f', '0x5e'),
                ('Allow', 'return d', 'return box', 'ret d', 'ret box'),
                ('Take', 'n != 9', 'n != 8', '0x9', '0x8'),
                ('Take', 'prior + 1', 'prior + 2', '0x1)', '0x2)'),
                ('Take', 'prior != 0', 'prior != 1', 'eq n z', 'eq n (lit 0x1)'),
                ('Take', 'box + 2048', 'box + 1024', '0x800', '0x400'),
                ('Take', 'load64 n 131080', 'load64 n 131072', ') slot (fun', ') (lit 0x20000) (fun'),
                ('Take', 'n != 0', 'n != 1', 'eq parent z', 'eq parent (lit 0x1)'),
                ('Take', 'ring d 131088', 'ring box 131088', '0x20010) d', '0x20010) box'),
                *((op, 'ring 0 131088', 'ring d 131088', '0x20010) z', '0x20010) d')
                  for op in ('Take', 'Drop')),
                ('Carrier', 'ring 131080', 'ring 131072', '0x20008', '0x20000'),
                ('Carrier', 'n == 0 goto allowed', 'n == 2 goto allowed', 'eq n z', 'eq n (lit 0x2)'),
                ('Carrier', 'n != 1', 'n != 2', 'eq n one', 'eq n (lit 0x2)'),
                ('Carrier', 'ring 131088', 'ring 131080', '0x20010', '0x20008'),
                ('Carrier', 'n == 0 goto denied', 'n == 2 goto denied', 'eq d z', 'eq d (lit 0x2)'),
                ('Carrier', 'load64 n 32', 'load64 n 24', '0x20)', '0x18)'),
                ('Carrier', 'n == 1', 'n == 2', 'eq refs one', 'eq refs (lit 0x2)'),
                ('Carrier', 'return 1', 'return 2', 'ret one', 'ret (lit 0x2)'),
                ('Carrier', 'return 0', 'return 2', 'ret z', 'ret (lit 0x2)'),
                ('Drop', 'ring - 2048', 'ring - 1024', '0x800', '0x400'),
                ('Drop', 'return 0', 'return 1', 'ret z', 'ret (lit 0x1)'),
                ('Drop', 'n != 9', 'n != 8', '0x9', '0x8'),
                ('Drop', 'n - 1', 'n - 2', '0x1)', '0x2)'),
                ('Drop', 'refs != 0', 'refs != 1', 'eq refs z', 'eq refs (lit 0x1)'),
                ('Drop', 'localShutdown p 3', 'localShutdown p 1', '0x3)', '0x1)'),
                ('Drop', 'p 0 48', 'p 0 40', '0x30', '0x28'),
                ('Drop', 'p 0 16', 'p 0 8', '0x10', '0x8'),
                *((op, 'store64 ring n 131080', 'store64 ring n 131072',
                   'store ring slot', 'store ring (lit 0x20000)') for op in ('Take', 'Drop')),
                *((op, 'load64 ring 131080', 'load64 ring 131072',
                   'read64 ring slot', 'read64 ring (lit 0x20000)') for op in ('Take', 'Drop')),
            ):
                decl = 'Loan' + name + 'Checked'
                with self.subTest(decl=decl, mutation=new):
                    for file, marker, before, after in (
                        ('PairLoan.form', 'proc loan', old, new),
                        ('PairLoanFlow.form', 'def Loan', term, replacement),
                    ):
                        prefix, start, rest = (HERE / file).read_text().partition(marker + name)
                        body, sep, tail = rest.partition(marker)
                        self.assertEqual(body.count(before), 1)
                        (root / file).write_text(prefix + start + body.replace(before, after) + sep + tail)
                    profile.write_bytes(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module PairLoan [0-9a-f]{64}$',
                                             b'module PairLoan ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
