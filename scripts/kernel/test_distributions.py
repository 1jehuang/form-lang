"""Offline negative controls for the distribution runner. No VMs or network."""
from dataclasses import replace
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import check_distributions as matrix
else:
    import check_distributions as matrix


class DistributionMatrix(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.image = self.work / 'root.cpio'
        self.image.write_bytes(b'test input')
        self.release = replace(matrix.RELEASES['debian'], image=matrix.digest(self.image))
        self.token = '69bf' * 8
        self.output = matrix.expected(self.release, self.token)

    def test_check_requires_current_checkout(self):
        check = subprocess.CompletedProcess([], 0, b'image (checkout matched)\n', b'')
        with patch.object(subprocess, 'run', return_value=check) as run, \
                patch.object(matrix, 'digest', side_effect=['host', 'guest', 'linux']):
            self.assertEqual(matrix.checked_inputs(), (check.stdout, 'host', 'guest', 'linux'))
            self.assertTrue(run.call_args.kwargs['check'])
            self.assertEqual(run.call_args.args[0], [matrix.KERNEL.with_name('form-os'), 'check'])
            check.stdout = b'image (portable artifact; no checkout checked)\n'
            with self.assertRaises(ValueError):
                matrix.checked_inputs()

    def test_bad_archives_never_boot(self):
        with patch.object(matrix, 'linux', side_effect=AssertionError), \
                patch.object(matrix, 'guest', side_effect=AssertionError):
            for name, release in matrix.RELEASES.items():
                (self.work / release.archive).write_bytes(b'not a distribution')
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'size'):
                    matrix.check(self.work, name)

    def test_reference_boot_evidence(self):
        version = b'Linux version ' + os.uname().release.encode() + b' test\r\n'
        marker = b'Run /init as init process\r\n'
        serial = self.output.replace(b'\n', b'\r\n')
        data = version + marker + serial
        self.assertEqual(matrix.linux_payload(data), self.output)
        for bad in (marker + serial, version + data, version + serial, version + serial + marker,
                    version + marker + marker + serial, version + marker + self.output,
                    data + b'Kernel panic'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                matrix.linux_payload(bad)

    def test_unit_status_requires_order_and_wait(self):
        units = SimpleNamespace(WRITE='FORM:write', READ='FORM:read', STATUS=23)
        write, read = b'FORM:write\n', b'FORM:read\n'
        end = b'Linux: manager exited 23\nFORM CONTROL DONE\n'
        matrix.check_unit_status(b'boot logs\n' + write + b'other log\n' + read + end, units)
        for payload in (read + end, read + write + end, write + write + read + end,
                        write + read + end.replace(b'23', b'0'), write + read + end[:-1],
                        write + read + b'FORM CONTROL DONE\n', write + read + end * 2,
                        write + read + b'Linux: no normal manager exit\n' + end,
                        b'ExecStart=echo FORM:write\n' + read + end):
            with self.subTest(payload=payload), self.assertRaises(RuntimeError):
                matrix.check_unit_status(payload, units)

    def test_units_check_image_before_form(self):
        units = SimpleNamespace(WRITE='FORM:a', READ='FORM:b', STATUS=23, entry=lambda: ['test'])

        def change(image, work, entry):
            image.write_bytes(b'changed archive')
            return b'FORM:a\nFORM:b\nLinux: manager exited 23\nFORM CONTROL DONE\n'

        with patch.object(matrix, 'linux_units', side_effect=change), \
                patch.object(matrix, 'launch', side_effect=AssertionError), \
                self.assertRaisesRegex(RuntimeError, 'service image changed'):
            matrix.compare_units(self.release, self.image, self.work, units)

    def test_untraced_unit_launch(self):
        entry = ['/usr/bin/bash', '-c', 'guest only']
        for backend in ('kvm', 'tcg'):
            with patch.object(subprocess, 'run') as run:
                matrix.launch(self.image, self.work, backend, entry)
                command = run.call_args.args[0]
                self.assertEqual(command[0:2], [matrix.KERNEL, '--' + backend])
                self.assertNotIn('--trace', command)
                self.assertIn('--root', command)
                self.assertIn('--report', command)
                self.assertEqual(command[command.index('--initramfs'):],
                                 ['--initramfs', self.image, '--', *entry])
                self.assertEqual(run.call_args.kwargs['cwd'], self.work)
                self.assertEqual(run.call_args.kwargs['input'], b'')

    def test_marker_is_not_a_form_exit(self):
        banner = b'Form Kernel: x86_64\n'
        exit_line = b'\nForm Kernel: exit 0x0 \n'
        complete = banner + self.output + exit_line
        job = subprocess.CompletedProcess([], 0, complete, b'')
        self.assertEqual(matrix.form_payload(job), self.output)
        for rc, out, error in [(1, complete, b''), (0, complete, b'warning'),
                               (0, self.output + exit_line, b''), (0, complete + b'!', b''),
                               (0, banner + self.output, b'')]:
            with self.subTest(rc=rc, out=out, error=error), self.assertRaises(RuntimeError):
                matrix.form_payload(subprocess.CompletedProcess([], rc, out, error))

    def test_agreement_is_not_enough(self):
        for i, bad in enumerate([b'FORM CONTROL DONE\n', self.output * 2,
                                 matrix.expected(self.release, '3' * 32),
                                 self.output.replace(b'absent=1', b'absent=0'),
                                 self.output.replace(b'os=debian', b'os=ubuntu')]):
            with self.subTest(i=i), patch.object(matrix, 'linux', return_value=bad), \
                    patch.object(matrix, 'guest', return_value=bad), self.assertRaises(RuntimeError):
                matrix.compare(self.release, self.image, self.work / str(i), matrix.WORKLOAD,
                               self.token, self.output, 'fixture')

    def test_changed_image_stops_comparison(self):
        def change(*args):
            self.image.write_bytes(b'other input')
            return self.output

        with patch.object(matrix, 'linux', side_effect=change), \
                patch.object(matrix, 'guest', side_effect=AssertionError), self.assertRaises(RuntimeError):
            matrix.compare(self.release, self.image, self.work / 'trial', matrix.WORKLOAD,
                           self.token, self.output, 'fixture')

    def test_provisioning_needs_preserved_edits_and_removal(self):
        for name in ('opensuse', 'arch'):
            release = matrix.RELEASES[name]
            expected = matrix.tmpfiles_expected(name, self.token)
            self.assertTrue(expected.startswith(release.packages.splitlines()[0].encode() + b'\n'))
            self.assertEqual(expected.count(b'750\n640\n'), 2)
            self.assertIn(b'round=2 value=edited:' + self.token.encode() + b'\nremoved\n', expected)
            for i, part in enumerate((b'edited:', b'removed\n', b'640\n')):
                with self.subTest(name=name, part=part), \
                        patch.object(matrix, 'linux', return_value=expected.replace(part, b'')), \
                        patch.object(matrix, 'guest', side_effect=AssertionError), \
                        self.assertRaisesRegex(RuntimeError, 'different image or output'):
                    matrix.compare(self.release, self.image, self.work / (name + str(i)),
                                   matrix.TMPFILES, self.token, expected, name)

    def test_account_creation_and_replay(self):
        for name in ('opensuse', 'arch'):
            release = matrix.RELEASES[name]
            want = matrix.sysusers_expected(name, self.token)
            rows = want.splitlines()
            self.assertEqual(rows[1], b'round=1')
            self.assertEqual(rows[6], b'round=2')
            self.assertEqual(rows[2:6], rows[7:11])
            self.assertEqual(rows[2].split(b':')[2:5], [b'278', b'278', b'Form ' + self.token.encode()])
            self.assertEqual(rows[3:6], [b'formtest:x:278:', b'644', b'644'])
            for i, bad in enumerate((want.replace(b':278:', b':279:'), want.replace(rows[3], b''),
                                     want.replace(b'644', b'666', 1), want.replace(b'round=2', b''),
                                     want.replace(self.token.encode(), b'other', 1))):
                with self.subTest(name=name, i=i), patch.object(matrix, 'linux', return_value=bad), \
                        patch.object(matrix, 'guest', side_effect=AssertionError), \
                        self.assertRaisesRegex(RuntimeError, 'different image or output'):
                    matrix.compare(self.release, self.image, self.work / (name + str(i)),
                                   matrix.SYSUSERS, self.token, want, name)

    def test_package_data_and_version(self):
        for name in ('debian', 'ubuntu'):
            rows = matrix.dpkg_transaction.expected(name, self.token).splitlines()
            self.assertEqual((rows[1], rows[-2:]), (b'absent=1', [b'absent=1', b'FORM CONTROL DONE']))
            for i, version in enumerate((b'1.0-1', b'1.0-2')):
                self.assertIn(b':' + version + b':all:install ok installed', rows[2 + 2*i])
                raw = b'version:' + version + b'\x00' + self.token.encode() + b'\xff\n'
                self.assertEqual(rows[3 + 2*i].split()[0], hashlib.sha256(raw).hexdigest().encode())


if __name__ == '__main__':
    unittest.main()
