"""ABI changes must fail at their Form flows or laws, not just stale digests."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class DistributionContracts(unittest.TestCase):
    def challenge(self, module, architecture, companion, cases):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            if architecture == 'BanksProfile':
                # Mirror the production launcher's flat import namespace.
                for row in (HERE / 'tenant/launcher.sha256').read_text().splitlines():
                    src = HERE.parents[1] / row.split()[1]
                    self.assertFalse((work / src.name).exists())
                    shutil.copyfile(src, work / src.name)
            else:
                for src in HERE.glob('*.form'):
                    shutil.copyfile(src, work / src.name)
            code, profile, plan = [work / (name + '.form') for name in
                                   (module, architecture, companion)]
            source, pinned, proof = [p.read_text() for p in (code, profile, plan)]
            frame = work / 'evidence'

            def check():
                return subprocess.run([FORM, '--proof-frame', code.name, frame], cwd=work,
                                      capture_output=True, timeout=600)

            accepted = check()
            self.assertEqual(accepted.returncode, 0, accepted.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for old, new, expected, change in cases:
                with self.subTest(old=old, new=new, expected=expected):
                    self.assertEqual(source.count(old), 1)
                    code.write_text(source.replace(old, new))
                    if change:
                        self.assertEqual(proof.count(change[0]), 1)
                    plan.write_text(proof.replace(*change) if change else proof)
                    profile.write_text(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    match = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                         rb'([a-f0-9]{64})\n', stale.stderr)
                    self.assertIsNotNone(match, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    prefix = f'module {module} '
                    updated, count = re.subn('(?m)^' + prefix + '[a-f0-9]{64}$',
                                             prefix + match[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {expected} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)

    def test_fdinfo_metadata(self):
        guard = 'if tmp != 22 goto finish'
        mode = 'mode = 0x8124\nrdev = 0'
        self.challenge('Stat', 'Architecture', 'StatFlow', [
            (guard, 'if tmp != 21 goto finish', 'ArchFlow_statCall_descriptor', None),
            (mode, 'mode = 0x21b6\nrdev = 0', 'ArchFlow_statCall_descriptor', None),
            (mode, 'mode = 0x8124\nrdev = 0x501', 'ArchFlow_statCall_descriptor', None),
        ])

    def test_terminal_directory(self):
        guard = 'if kind < 2 goto component'
        split = 'lt kind (lit 0x2) resume'
        self.challenge('Names', 'Architecture', 'ResolveFlow', [
            (guard, 'if kind == 0 goto component', 'ArchFlow_nsResolve_skip', None),
            (guard, 'if kind < 1 goto component', 'ScopeDotChecked',
             (split, 'lt kind (lit 0x1) resume')),
            (guard, 'if kind < 3 goto component', 'ScopeDotChecked',
             (split, 'lt kind (lit 0x3) resume')),
        ])

    def test_mkdir_leaf(self):
        leaf = 'if kind == 1 goto done'
        self.challenge('Names', 'Architecture', 'ResolveFlow', [
            ('if c != 0 goto inspect', 'if c == 0 goto inspect', 'ArchFlow_nsResolve_lookup', None),
            (leaf, 'if kind == 2 goto done', 'ScopeLeafChecked',
             ('eq ch (lit NamesZero) (eq kind (lit 0x1) finish inspect)',
              'eq ch (lit NamesZero) (eq kind (lit 0x2) finish inspect)')),
        ])

    def test_lock_route(self):
        high = 'if arg > 38 goto invalid'
        self.challenge('Fd', 'Architecture', 'FdFlow', [
            (high, 'if arg > 7 goto invalid', 'ArchFlow_fdControl', None),
            (high, 'if arg > 37 goto invalid', 'LockRangeChecked',
             ('lt cmd (lit FdFlowWord0x5) invalid (lt (lit FdOfdLast)',
              'lt cmd (lit FdFlowWord0x5) invalid (lt (lit 0x25)')),
        ])

    def test_final_release(self):
        self.challenge('Locks', 'Architecture', 'LocksFlow', [
            ('if owner != 0 goto table', 'if owner == 0 goto table', 'ArchFlow_flockDrop', None),
            ('owner = load64 desc 32', 'owner = load64 desc 24', 'LockLastChecked',
             ('read desc (lit 0x20) (fun (refs', 'read desc (lit 0x18) (fun (refs')),
        ])

    def test_record_owners(self):
        policy = 'RecordPolicyChecked'
        self.challenge('RecordLocks', 'Architecture', 'RecordLocksFlow', [
            ('if op < 36 goto invalid', 'if op < 35 goto invalid', 'ArchFlow_recordLock', None),
            ('op = op - 31', 'op = op - 30', policy,
             ('sat op (lit 0x1f)', 'sat op (lit 0x1e)')),
            ('v = load32 ptr 24', 'v = load32 ptr 20', policy,
             ('read32 ptr (lit 0x18)', 'read32 ptr (lit 0x14)')),
            ('refs = load64 desc 32', 'refs = load64 desc 24', policy,
             ('read64 desc (lit 0x20) (fun (refs', 'read64 desc (lit 0x18) (fun (refs')),
            ('store32 ptr v 24', 'store32 ptr pid 24', 'ArchFlow_recordLock_scan', None),
        ])

    def test_pidfd_directory(self):
        self.challenge('ProcBoot', 'Architecture', 'ProcBootFlow', [
            ('nsDir p 0x4140', 'nsDir p 0x41ed', 'ArchFlow_procBoot', None),
            ('nsDir p 0x4140\nif v == 0', 'nsDir p 0x4140\nif v == 1', 'PBRegistrationChecked',
             ('directory pbFdInfo (lit 0x4140) (fun (v : V) => eq v z miss s0)',
              'directory pbFdInfo (lit 0x4140) (fun (v : V) => eq v (lit 0x1) miss s0)')),
        ])

    def test_pidfd_lookup(self):
        self.challenge('ProcIdentity', 'Architecture', 'SelfOpenLaw', [
            ('node = call fdEntry v', 'node = call fdEntry num', 'ArchFlow_selfOpen', None),
            ('if v != 13 goto missing', 'if v != 12 goto missing', 'SelfOpenChecked',
             ('eq kind (lit 0xd) (options fd)', 'eq kind (lit 0xc) (options fd)')),
            ('pid = load64 node 8', 'pid = load64 node 16', 'SelfOpenChecked',
             ('read64 fd (lit 0x8)', 'read64 fd (lit 0x10)')),
            ('if v != 0 goto captured', 'if v == 0 goto captured', 'SelfOpenChecked',
             ('eq alive z (snapshot z) (snapshot pid)', 'eq alive z (snapshot pid) (snapshot z)')),
            ('procFile num 0 flags pid', 'procFile num node flags pid', 'ArchFlow_selfOpen', None),
        ])

    def test_pidfd_fields(self):
        self.challenge('ProcFile', 'Architecture', 'ProcFileFlow', [
            ('t = tag - 0x100000000', 't = tag - 0x100000001', 'ArchFlow_procRenderNode', None),
            ('key = addr pfNSp\nv = call piLine h key t 3',
             'key = addr pfNSp\nv = call piLine h key tag 3', 'CPNodeChecked',
             ('line h nsLabel pid (lit 0x3)', 'line h nsLabel tag (lit 0x3)')),
            ('if v == 0 goto bad\nkey = addr pfNSp', 'if v == 1 goto bad\nkey = addr pfNSp',
             'CPNodeChecked', ('=> eq x (lit PFWord0) (ret (lit PFWord0))\n      (line h nsLabel',
                               '=> eq x (lit PFWord1) (ret (lit PFWord0))\n      (line h nsLabel')),
        ])
        self.challenge('ProcIdentity', 'Architecture', 'ProcIdentityFlow', [
            ('call procByte out 45', 'call procByte out 43', 'PiFieldChecked',
             ('byte out (lit 0x2d)', 'byte out (lit 0x2b)')),
        ])

    def test_cpu_features(self):
        policy = 'lpvCpuMask'
        flow = 'ArchFlow_vrFeatures_dispatch'
        self.challenge('Vcpu', 'BanksProfile', 'LaunchCheckVcpu', [
            ('x = x & 0x40982201', 'x = x & 0x40000000', flow, None),
            ('store32 dst x 148', 'store32 dst x 144', flow, None),
            ('rc = x & 0x40000000', 'rc = x & 0x40982201', policy,
             ('eq (band raw (n 0x40000000))', 'eq (band raw (n 0x40982201))')),
            ('x = x & 0x40982201', 'x = x & 0x50982201', policy,
             ('band raw (n 0x40982201)', 'band raw (n 0x50982201)')),
            ('x = x & 1\n', 'x = x & 3\n', policy,
             ('band raw (n 0x1)', 'band raw (n 0x3)')),
            ('store32 dst x 148', 'store32 dst x 144', policy,
             ('wr dst (n 0x94) (band raw', 'wr dst (n 0x90) (band raw')),
        ])


if __name__ == '__main__':
    unittest.main()
