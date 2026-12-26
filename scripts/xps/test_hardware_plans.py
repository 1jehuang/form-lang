"""Offline rejection controls for the native hardware plans. No linking or execution."""
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


def architecture(profile):
    data = profile.read_bytes()
    lines = data.decode().splitlines()
    modules = [line.split()[1] for line in lines if line.startswith('module ')]
    contracts = [line.split()[1] for line in lines if line.startswith('contract ')]
    return ':'.join(['2', hashlib.sha256(data).hexdigest(), *contracts]) + ' ' + ' '.join(modules)


FLOW_ERROR = 'invalid, cyclic or excessive architecture flow\n'


class HardwarePlans(unittest.TestCase):
    def reject(self, module, failure, *edits):
        directory = HERE if module == 'Device' else HERE.parent / 'kernel'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = module + '.form'
            pending = [source]
            while pending:
                name = pending.pop()
                if not (root / name).exists():
                    text = (directory / name).read_text()
                    (root / name).write_text(text)
                    pending.extend(dep + '.form' for dep in re.findall(r'(?m)^import ([a-zA-Z0-9_]+)', text))
            profile = root / ('XpsDevices.form' if module == 'Device' else 'XpsHardware.form')
            profile.write_bytes((directory / profile.name).read_bytes())
            for stem, old, new in edits:
                path = root / (stem + '.form')
                text = path.read_text()
                self.assertEqual(text.count(old), 1, old)
                path.write_text(text.replace(old, new))

            def refused():
                output = root / (module + '.s')
                result = subprocess.run([FORM, '--assembly', '--architecture', architecture(profile),
                                         source, output], cwd=root, capture_output=True, timeout=90)
                self.assertFalse(output.exists())
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(result.stdout, b'')
                return result.stderr.decode()

            stale = refused()
            match = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale)
            self.assertIsNotNone(match, stale)
            updated, count = re.subn(rf'(?m)^module {module} [0-9a-f]{{64}}$',
                                     f'module {module} {match[1]}', profile.read_text())
            self.assertEqual(count, 1)
            profile.write_text(updated)
            # Exact machine matching reports a flow error before declaration checking.
            expected = FLOW_ERROR if failure == FLOW_ERROR else f'declaration {failure} failed type checking\n'
            self.assertEqual(refused(), expected)

    def test_no_state_branch(self):
        self.reject('XpsRaw', FLOW_ERROR, ('XpsRaw', 'jne xpsNoState', 'je xpsNoState'))

    def test_cpuid_destination(self):
        self.reject('XpsRaw', FLOW_ERROR, ('XpsRaw', 'movq %rdx,%r8', 'movq %rdx,%r9'))

    def test_reply_offset(self):
        self.reject('XpsRaw', 'xpsIdB', ('XpsReply', 'At XpsId_ebx 4', 'At XpsId_ebx 8'))

    def test_xe_veto(self):
        self.reject('XpsQuery', 'xeVeto', ('XpsVeto', 'conflict hb hc hd (P next)',
                                           'conflict hb hc hd (P stop)'))

    def test_efi_signature(self):
        self.reject('XpsQuery', 'ArchFlow_xpsEfiCpu', ('XpsQuery', '0x54474354', '0x54474355'))

    def test_efi_signature_and_plan(self):
        self.reject('XpsQuery', 'xpsEfiGate', ('XpsQuery', '0x54474354', '0x54474355'),
                    ('XpsQueryPlan', 'let first := eq b (lit 0x54474354)',
                     'let first := eq b (lit 0x54474355)'))

    def test_osxsave(self):
        # CPUID.1:ECX bit 27 maps to bit 2 of the vector key.
        self.reject('XpsQuery', 'ArchFlow_xpsCanAdd', ('XpsQuery', 'key != 127', 'key != 123'))

    def test_walk_permission(self):
        self.reject('XpsWalk', 'ArchFlow_xpsWalk', ('XpsWalk', 'bits = bits & op', 'bits = bits | op'))

    def test_domain_miss(self):
        self.reject('Device', 'ArchFlow_sameGroup', ('Device', 'if a == 0 goto no', 'if a == 1 goto no'))


if __name__ == '__main__':
    unittest.main()
