"""Exercise real loan and futex contracts with one minimal forward peer."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
MODULES = ('PairLoan', 'PairLoanFlow', 'PairLoanLaw', 'LoanSafety', 'Words')


def digest(files, names):
    return sha256(''.join(f'{n}\0{files[n]}\0' for n in names).encode()).hexdigest()


class ScopedInvariant(unittest.TestCase):
    def check(self, files, rows, reject=None):
        module = self.modules[0]
        profile = f'''architecture 2
module {module} {digest(files, self.modules)}
{rows}module Peer {digest(files, ('Peer', 'Words'))}
proc {self.peer} {self.arity} -----/-----
flow {self.peer} Stub
law stubProof : forall (p : Prop), p -> p
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, text in dict(files, Architecture=profile).items():
                (root / f'{name}.form').write_text(text)
            key = f'2:{sha256(profile.encode()).hexdigest()} {module} Peer'
            out = root / 'out'
            out.write_bytes(b'previous')
            args = [FORM, '--proof-frame' if reject else '--check',
                    '--architecture', key, root / f'{module}.form']
            if reject:
                args.append(out)
            result = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=45)
            if reject:
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(f'declaration {reject} failed type checking', result.stderr)
                self.assertEqual(out.read_bytes(), b'previous')
            else:
                self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout + result.stderr


class LoanInvariant(ScopedInvariant):
    modules, peer, arity = MODULES, 'localShutdown', 2

    def test_loan(self):
        files = {n: (HERE / f'{n}.form').read_text() for n in MODULES}
        section = (HERE / 'Architecture.form').read_text().split('module PairLoan ')[1]
        original, rows = section.split('\nmodule ', 1)[0].split('\n', 1)
        self.assertEqual(original, digest(files, MODULES))
        rows += '\n'
        plan = files['PairLoanFlow'].split('def LoanDrop ', 1)[1].split('\ndef ', 1)[0]
        ops = plan.split('(shutdown', 1)[0]
        files['Peer'] = f'''import Words
system implements Architecture
proc localShutdown p how
return p
end
def Stub {ops}(p how : V) : R := ret p
theorem stubProof (p : Prop) (h : p) : p := h
'''
        self.assertIn('checked ArchInvariant_Loans ', self.check(files, rows))
        self.check(files, rows.replace('LqBoot LqGood', 'LqGood LqGood'), 'ArchStart_Loans')

        # The old order left a stale descriptor between the two writes.
        # Revert both source and plan together, not just the quotation.
        old = 'store64 ring 0 131088\nstore64 ring n 131080\nif refs'
        self.assertEqual(files['PairLoan'].count(old), 1)
        clear = 'store ring (lit 0x20010) z'
        update = 'store ring slot (sat n (lit 0x1))'
        ordered = f'{clear}\n        ({update}'
        self.assertEqual(files['PairLoanFlow'].count(ordered), 1)
        former = dict(files)
        former['PairLoan'] = files['PairLoan'].replace(
            old, 'store64 ring n 131080\nstore64 ring 0 131088\nif refs')
        former['PairLoanFlow'] = files['PairLoanFlow'].replace(ordered, f'{update}\n        ({clear}')
        self.check(former, rows, 'LoanDropChecked')

        # Preserve proof dependencies but redirect the flow to a coherent
        # replacement that records d instead of clearing the slot.
        files['PairLoan'] = files['PairLoan'].replace(old, old.replace(' 0 ', ' d '))
        files['PairLoan'] += '\ndef ChangedDrop ' + plan.replace('0x20010) z', '0x20010) d') + '\n'
        rows = rows.replace('flow loanDrop LoanDrop', 'flow loanDrop ChangedDrop')
        self.check(files, rows.split('invariant ')[0])
        self.check(files, rows, 'ArchStep_loanDrop')


class FutexInvariant(ScopedInvariant):
    modules, peer, arity = ('Futex', 'FutexFlow', 'Words'), 'userOk', 3

    def test_fx_time(self):
        files = {n: (HERE / f'{n}.form').read_text() for n in ('Words', 'FutexFlow')}
        source = (HERE / 'Futex.form').read_text()
        start = source.index('system implements Architecture')
        end = source.index('\nend\n', source.index('proc fxTime ')) + 5
        files['Futex'] = 'import FutexFlow\n' + source[start:end]
        arch = (HERE / 'Architecture.form').read_text()
        rows = arch[arch.index('proc fxTime '):arch.index('proc fxScan ')]
        ops = files['FutexFlow'].split('def PFT2 ', 1)[1].split('(probe ', 1)[0]
        files['Peer'] = f'''import Words
system implements Architecture
proc userOk p size mode
return p
end
def Stub {ops}(p size mode : V) : R := ret p
theorem stubProof (p : Prop) (h : p) : p := h
'''
        self.assertIn('checked ArchResource_fxTime ', self.check(files, rows))
        # Keep the plan coherent while crossing the probed range by one byte.
        for name, op in [('Futex', 'ns = load64 ptr 8'), ('FutexFlow', 'read64 ptr (lit 0x8) (fun (ns : V)')]:
            self.assertEqual(files[name].count(op), 1)
            files[name] = files[name].replace(op, op.replace('8', '9'))
        self.check(files, rows.split('resource ')[0])
        self.check(files, rows, 'ArchResource_fxTime')


class InvariantAdmission(unittest.TestCase):
    """Exercise the adapters, not substitutes for the term checks above."""
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)

    def adapter(self, name, *files, reject='', receipt=False):
        cmd = ['awk', '-v', f'receipt={int(receipt)}', '-f', HERE / 'access' / (name + '.awk')]
        result = subprocess.run([*cmd, *files], cwd=self.directory, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1 if reject else 0, result.stderr)
        if reject:
            self.assertIn(reject, result.stderr)

    def test_transcript(self):
        # Isolate the receipt parser. Only the publisher runs it on a new strict build.
        profile = self.directory / 'Architecture.form'
        rows = (HERE / profile.name).read_text()
        profile.write_text(rows)
        transcript = self.directory / 'kernel.log'
        terms = ('ArchStart_Loans ArchInvariant_Loans ArchStep_loanAllow ArchStep_loanTake '
                 'ArchStep_loanDrop ArchStep_loanCarrier ArchStep_localShutdown '
                 'ArchResource_platformUname ArchResource_fxTime ArchResource_fxCheck '
                 'ArchFlow_platformUname ArchFlow_fxTime ArchFlow_fxCheck ArchFlow_localStop '
                 'ArchFlow_localPair ArchFlow_localPair_scan ArchFlow_localPair_init '
                 'ArchFlow_localShutdown ArchFlow_loanAllow ArchFlow_loanTake ArchFlow_loanDrop '
                 'ArchFlow_loanCarrier ArchResult_pgEntry ArchFlow_pgLimit ArchFlow_pgTake '
                 'ArchFlow_pgWalk ArchFlow_pgWalk_step ArchFlow_pgPermitted ArchFlow_pgFill '
                 'ArchFlow_pgBytes ArchFlow_pgBytes_scan ArchFlow_pgBytes_rights ArchFlow_pgBytes_transfer '
                 'ArchFlow_userOk ArchLaw_clockFrame').split()
        notices = []
        for row in rows.splitlines():
            if row.startswith('trust '):
                _, name, arity, _, policies = row.split(maxsplit=4)
                terms.extend((f'ArchReturn_{name}', f'ArchFail_{name}'))
                notices.append(f'assume {name} {arity} {policies}\n')
        lines = {t: f'checked {t} by term\n' for t in terms}
        log = ''.join(lines.values()) + ''.join(notices)
        transcript.write_text(log)
        self.adapter('Induction', profile, transcript, receipt=True)
        for bad in (log.removesuffix(notices[-1]), log + notices[0],
                    log.replace(notices[0], notices[0].replace('ArchReady', 'Other')),
                    log.replace(notices[0] + notices[1], notices[1] + notices[0])):
            transcript.write_text(bad)
            self.adapter('Induction', profile, transcript, receipt=True, reject='external assumption')
        for term in terms:
            with self.subTest(term=term):
                for replacement in ('', lines[term] * 2, lines[term].replace('term', 'decide')):
                    transcript.write_text(log.replace(lines[term], replacement))
                    self.adapter('Induction', profile, transcript, receipt=True,
                                 reject='missing or repeated term ' + term)
        for field in ('law clockFrame : PreservesData', 'resource fxTime 1 read',
                      'external localShutdown LqShutdown', 'flow loanTake LoanTake',
                      'flow localPair PLP', 'cut localPair scan JLPs', 'cut localPair init JLPi',
                      'flow userOk P_userOk', 'cut pgBytes rights JPBr', 'cut pgWalk step JPWs'):
            with self.subTest(field=field):
                self.assertEqual(rows.count(field), 1)
                profile.write_text(rows.replace(field, field + ' Changed'))
                self.adapter('Induction', profile, reject='invariant admission: missing or repeated')

    def test_embedded_laws(self):
        root = FORM.parent
        libraries = [root / 'FormLang' / (n + '.form') for n in ('Invariant', 'Capability')]
        host = self.directory / 'host.txt'
        tables = (root / 'bootstrap' / host.name).read_text()
        host.write_text(tables)
        self.adapter('Prelude', host, *libraries)
        for key in (312, 382, 827, 859, 874, 880):
            with self.subTest(template=key):
                line, = (s for s in tables.splitlines(keepends=True) if s.split()[:1] == [str(key)])
                for replacement in ('', line * 2, line.rstrip() + ' Changed\n'):
                    host.write_text(tables.replace(line, replacement))
                    self.adapter('Prelude', host, *libraries, reject='invariant calculus')


if __name__ == '__main__':
    unittest.main()
