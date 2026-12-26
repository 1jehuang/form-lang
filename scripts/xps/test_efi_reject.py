"""Synthetic direct fallback receipts. No guest execution."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import MagicMock, Mock, patch

if __package__:
    from . import compare, efi_guest
    from .efi_guest import require_unsupported
else:
    import compare
    import efi_guest
    from efi_guest import require_unsupported


TARGET = (b'Boot00AB "UEFI QEMU NVMe Ctrl FORMTCG 1" from PciRoot(0x0)/Pci(0x5,0x0)'
          b'/NVMe(0x1,00-00-00-00-00-00-00-00)')
LOAD = b'BdsDxe: loading ' + TARGET + b'\r\n'
START = b'BdsDxe: starting ' + TARGET + b'\r\n'
FAIL = b'BdsDxe: failed to start ' + TARGET + b': Unsupported\r\n'
END = b'BdsDxe: No bootable option or device was found.\r\n'
SERIAL = LOAD + START + FAIL + END


class BootBoundary(unittest.TestCase):
    def test_tcg_only(self):
        normal = efi_guest._qemu()
        negative = efi_guest._qemu(withhold_identity=True)
        self.assertEqual(len(normal), len(negative))
        self.assertEqual([(x, y) for x, y in zip(normal, negative) if x != y], [
            ('max', 'max,tcg-cpuid=off'), ('file:serial', 'stdio'), ('file:wire', 'file:rejected')])
        for args in (normal, negative, efi_guest._qemu(virtio=True)):
            for flag in ('-no-user-config', '-nodefaults', '-no-reboot'):
                self.assertEqual(args.count(flag), 1)
            for option, value in [('-machine', 'q35'), ('-smp', '1'), ('-nic', 'none'),
                                  ('-accel', 'tcg,thread=single'), ('-monitor', 'none'),
                                  ('-display', 'none'), ('-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on')]:
                self.assertEqual(args.count(option), 1)
                self.assertEqual(args[args.index(option) + 1], value)
            for arg in args:
                self.assertNotRegex(str(arg), r'kvm|vfio|/dev/|^-net|^-fsdev|^-virtfs|^-blockdev')

    def test_isolated_vectors(self):
        normal = efi_guest._qemu()
        self.assertNotIn('-acpitable', normal)
        for name, options, changes, extra in [
                ('rejected', dict(withhold_identity=True), {'max': 'max,tcg-cpuid=off'}, []),
                ('no-keyboard', dict(board='no-keyboard'), {'q35': 'q35,i8042=off'}, []),
                ('duplicate-madt', dict(board='duplicate-madt'), {},
                 ['-acpitable', 'sig=APIC,rev=3,oem_id=FORM,oem_table_id=CONTROL,data=second.dat'])]:
            changes.update({'file:serial': 'stdio', 'file:wire': 'file:' + name})
            actual = efi_guest._qemu(**options)
            self.assertEqual(actual, [changes.get(x, x) for x in normal] + extra)

    def test_invalid_challenges(self):
        for flag in ('virtio', 'withhold_identity'):
            for value in (0, 1, None, 'false', [True]):
                with self.subTest(flag=flag, value=value), self.assertRaises(ValueError):
                    efi_guest._qemu(**{flag: value})
        for board in ('', 'rejected', 'no-keyboard ', '../duplicate-madt', False, 1, []):
            with self.subTest(board=board), self.assertRaises(ValueError):
                efi_guest._qemu(board=board)
        for board in (None, 'no-keyboard', 'duplicate-madt'):
            for virtio in (False, True):
                for hide in (False, True):
                    if sum((virtio, hide, board is not None)) > 1:
                        with self.subTest(board=board, virtio=virtio, hide=hide), self.assertRaises(ValueError):
                            efi_guest._qemu(board=board, virtio=virtio, withhold_identity=hide)

    def test_identity_sequence(self):
        for failure in (None, 0, 1, 2, 3):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as work:
                self.exercise_identity(Path(work), failure)

    def exercise_identity(self, work, failure):
        commands = [efi_guest._qemu(withhold_identity=True), efi_guest._qemu(board='no-keyboard'),
                    efi_guest._qemu(board='duplicate-madt'), efi_guest._qemu()]
        receipts = ('rejected', 'no-keyboard', 'duplicate-madt')
        events = []

        def medium(d, image, archive):
            self.assertEqual((image, archive), (b'efi', b'initrd'))
            self.assertEqual(events, [])
            events.append(d)

        def negative(cmd, *, cwd, **kwargs):
            index = len(events) - 1
            self.assertEqual(cwd, events[0])
            self.assertEqual(cmd, commands[index])
            if index == 2:
                self.assertEqual((cwd / 'second.dat').read_bytes(),
                                 bytes.fromhex('0000e0fe 01000000 00080000 01000000'))
            events.append(index)
            (cwd / receipts[index]).write_bytes(b'X' if failure == index else b'')
            return MagicMock()

        def positive(cmd, *, cwd, **kwargs):
            self.assertEqual(events, [cwd, 0, 1, 2])
            self.assertEqual(cmd, commands[3])
            events.append(3)
            (cwd / 'serial').write_bytes(START)
            (cwd / 'wire').write_bytes(b'\x03\x14\x00Form Kernel: x86_64\n\x04\x01\x00\x00')
            return Mock(stderr=b'', returncode=5 if failure == 3 else 3)

        with patch.object(efi_guest, 'application', return_value=b'efi') as app, \
                patch.object(efi_guest, 'media', side_effect=medium), \
                patch.object(efi_guest.subprocess, 'Popen', side_effect=negative), \
                patch.object(efi_guest.subprocess, 'run', side_effect=positive) as run, \
                patch.object(efi_guest.selectors, 'DefaultSelector') as selector, \
                patch.object(efi_guest.os, 'read', side_effect=[SERIAL, b''] * 3):
            selector.return_value.__enter__.return_value.select.return_value = True
            args = (work, 'loader', 'guest', b'initrd')
            if failure is None:
                result = efi_guest.identity_control(*args, expanded=b'newc')
                self.assertEqual(result, (0, b'', b'', b'Form Kernel: x86_64\n'))
            else:
                with self.assertRaises(ValueError):
                    efi_guest.identity_control(*args, expanded=b'newc')
            self.assertEqual(events[1:], list(range(4 if failure is None else failure + 1)))
            self.assertEqual(run.call_count, int(failure in (None, 3)))
            app.assert_called_once_with(events[0], *args[1:], expanded=b'newc')

    def test_direct_control_needs_positive_abi(self):
        want = compare.PROBES['abi'][3]
        rows = b''.join(f'BOOT {key}={want[key]:016x}\n'.encode() for key in compare.KEYS)
        out = rows + b'FORM CONTROL DONE\n'
        with patch.object(efi_guest, 'identity_control') as boot:
            args = ('work', 'loader', 'guest', b'initrd', b'newc', want)
            boot.return_value = (0, out, b'', b'')
            self.assertEqual(compare.check_entry(*args), dict(with_tcg_signature='ABI matched',
                                                               without_tcg_signature='EFI_UNSUPPORTED',
                                                               without_i8042='EFI_UNSUPPORTED',
                                                               duplicate_madt='EFI_UNSUPPORTED'))
            boot.assert_called_once_with(*args[:4], expanded=b'newc')
            for code, data, err in [(124, out, b''), (0, out, b'error'), (0, rows, b''),
                                    (0, out.replace(b'0001\n', b'0002\n', 1), b'')]:
                boot.return_value = (code, data, err, b'')
                with self.assertRaises((RuntimeError, ValueError)):
                    compare.check_entry(*args)

    def test_writable_refusal(self):
        # RootBoot status 78 ('N') must agree with both decoder and exit port.
        tree = Mock(selector='uuid', archive=b'tree')

        def refusal(work, loader, supervisor, archive, populate, expanded):
            self.assertEqual((archive, expanded), (tree.archive, None))
            populate('scratch', b'efi', archive)
            efi_guest.decode(b'N', 157)

        with patch.object(efi_guest, '_guest', side_effect=refusal):
            reason = efi_guest.writable_control(None, None, None, tree)
            self.assertEqual(reason, 'direct root options')
            tree.populate.assert_called_once_with('scratch', b'efi', reject_rw=True)
        for wire, code in ((b'N', 155), (b'NN', 157), (b'', 157), (b'N', -15)):
            with self.subTest(wire=wire, code=code), self.assertRaises(ValueError) as caught:
                efi_guest.decode(wire, code)
            self.assertNotIsInstance(caught.exception, efi_guest.RootRejected)

    def test_writable_unrelated_failure(self):
        tree = Mock(selector=None, archive=b'tree')
        with patch.object(efi_guest, '_guest') as guest:
            with self.assertRaises(ValueError):
                efi_guest.writable_control(None, None, None, tree)
            guest.assert_not_called()
            tree.selector = 'uuid'
            with self.assertRaises(RuntimeError):
                efi_guest.writable_control(None, None, None, tree)
            # A host failure that merely prints the expected reason is not a receipt.
            for failure in (efi_guest.RootRejected('root UUID'), OSError('read failed'),
                            ValueError('Form root rejected: direct root options')):
                guest.side_effect = failure
                with self.assertRaises(type(failure)) as caught:
                    efi_guest.writable_control(None, None, None, tree)
                self.assertIs(caught.exception, failure)

    def test_failure_is_not_a_qualification(self):
        buf = io.StringIO()
        with patch.object(compare.sys, 'argv', ['compare.py']), patch.object(compare.os, 'nice'), \
                patch.object(compare.guest_build, 'kernel_build', side_effect=RuntimeError('missing proof')), \
                redirect_stdout(buf):
            self.assertEqual(compare.main(), 2)
        report = json.loads(buf.getvalue())
        self.assertEqual(report['qualification'], 'not established')
        self.assertEqual(report['error'], 'missing proof')
        self.assertIs(report['physical_boot'], False)
        self.assertIs(report['drop_in'], False)
        self.assertTrue(any('TCG' in item for item in report['drop_in_blockers']))


class Unsupported(unittest.TestCase):
    def test_direct(self):
        self.assertIsNone(require_unsupported(b'\x1b[2J' + SERIAL, b''))
        prompt = b'BdsDxe: Press any key to enter the Boot Manager Menu.\r\n'
        self.assertIsNone(require_unsupported(SERIAL + prompt, b''))

    def test_ambiguous(self):
        for bad in (START + LOAD + FAIL + END, LOAD + FAIL + END, LOAD + START + FAIL,
                    LOAD + SERIAL, SERIAL * 2, SERIAL + START, b'Exception\r\n' + SERIAL,
                    SERIAL.replace(b'00AB', b'0001', 1), SERIAL.replace(b'00AB', b'AB'),
                    SERIAL.replace(b'NVMe', b'VirtIO'), SERIAL.replace(b'0x5', b'0x6'),
                    SERIAL.replace(b'failed to start', b'failed to load'),
                    SERIAL.replace(b'Unsupported', b'Device Error'),
                    SERIAL.replace(b'Unsupported', b'UnsupportedExtra')):
            with self.subTest(serial=bad), self.assertRaises(ValueError):
                require_unsupported(bad, b'')

    def test_guest_output(self):
        for wire in (b'A', b'\x04\x01\x00\x00', SERIAL):
            with self.assertRaises(ValueError):
                require_unsupported(SERIAL, wire)


if __name__ == '__main__':
    unittest.main()
