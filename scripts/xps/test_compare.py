"""Reject incomplete, echoed, reordered and stale VM receipts."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import compare, efi_kernel as efi, guest_build
    from .test_efi_kernel import closure
else:
    import compare
    import efi_kernel as efi
    import guest_build
    from test_efi_kernel import closure


class Receipts(unittest.TestCase):
    def test_status(self):
        rows = [f'BOOT {k}={i:016x}\r\n'.encode() for i, k in enumerate(compare.KEYS, 1)]
        rows[2] = b'BOOT opath_sys=ffffffffffffffea\r\n'
        done = b'FORM CONTROL DONE\r\n'
        out = b''.join(rows)
        self.assertEqual(compare.records(out + done)['opath_sys'], -22)
        for bad in (out, out + rows[0] + done, b''.join(reversed(rows)) + done,
                    out.replace(rows[3], rows[4]) + done, out + b'echo ' + done):
            with self.assertRaises(ValueError):
                compare.records(b'Linux boot\r\n' + bad)

    def test_early(self):
        log = (b'ARCH PID=1\nARCH EARLY 1 from-early\nARCH CONSOLE\nARCH PIPE\n'
               b'ARCH UID=0\nARCH RELEASE=release\nsystemd 262 (fixture)\nFORM CONTROL DONE\n')
        self.assertEqual(compare.shell(log)['uid'], 0)
        for stale in (b'', b'ARCH EARLY 0 from-early\n', b'ARCH EARLY 1 from-early\n' * 2):
            with self.assertRaises(ValueError):
                compare.shell(log.replace(b'ARCH EARLY 1 from-early\n', stale))

    def test_links(self):
        rows = [b'LINK PID=1', b'LINK CONSOLE', b'LINK Sc=0', b'LINK Hc=unlimited',
                b'LINK Sl=8192', b'LINK Hl=8192', b'FORM CONTROL DONE']
        report = b'\r\n'.join(rows) + b'\r\n'
        self.assertEqual(compare.links(report), dict(Sc='0', Hc='unlimited', Sl='8192', Hl='8192'))
        for bad in (report[:-2], report + report, report + b'LINK Sc=0\n',
                    report.replace(rows[0], b'LINK PID=2'), report.replace(rows[1], b''),
                    report.replace(rows[3], rows[2]), report.replace(rows[4], b'LINK Sl=-1'),
                    report.replace(rows[5], b'LINK Hl=unknown')):
            with self.assertRaises(ValueError):
                compare.links(bad)

    def test_service(self):
        prefix = b'systemd running in system mode\r\n[ OK ] Reached target Form control target.\r\n'
        cmd = (b'FORM PID1 CMD initrd=\\initramfs-linux.img ' +
               compare.boot_volume.CMDLINE.encode() + b'\r\n')
        pid = b'FORM PID1 TARGET 42\r\n'
        done = b'FORM CONTROL DONE\r\n'
        bus = b'FORM PID1 BUS Id=form-check.target\r\nActiveState=active\r\n'
        job = b'FORM PID1 JOB active 47 inactive 50 1/3 1/3 64:64 64:64\r\n'
        result = cmd + bus + job + pid + done
        good = prefix + result
        self.assertTrue(compare.service(good))
        self.assertTrue(compare.service(good.replace(b'\r\n', b'\n')))
        self.assertTrue(compare.service(good.replace(b'OK', b'\x1b[32mOK\x1b[0m')))
        manager, target = prefix.splitlines(keepends=True)
        for bad in (result, prefix, prefix + b'ExecStart=' + result,
                    good.replace(bus, b''), good + bus, good.replace(bus, bus * 2),
                    good.replace(job, b''), good + job, good.replace(job, job * 2),
                    good.replace(b'1/3 1/3', b'2/3 1/3'),
                    good.replace(b'1/3 1/3', b'1/3 1/max'),
                    good.replace(b' 1/3 1/3', b''),
                    good.replace(b' 64:64 64:64', b''),
                    good.replace(b'64:64 64:64', b'63:64 64:64'),
                    good.replace(b'64:64 64:64', b'64:64 64:256'),
                    good.replace(b'64:64 64:64', b'64:64 64:64 64:64'),
                    good.replace(job, job.replace(b'47', b'1')),
                    good.replace(job, job.replace(b'50', b'47')),
                    good.replace(job, job.replace(b'50', b'42')),
                    good.replace(job, job.replace(b'47', b'0047')),
                    good.replace(job, job.replace(b'inactive', b'active')),
                    good.replace(job, job.replace(b'active ', b'dead ')),
                    good.replace(job, job.replace(b'50', b'5\x1b[0m0')),
                    good.replace(bus + job, job + bus),
                    good.replace(b'Id=form-check', b'Id=form-other'),
                    good.replace(b'=active', b'=inactive'), good.replace(b'=active', b'=ac\x1b[0mtive'),
                    good.replace(pid, pid.replace(b'42', b'1')), good[:-2],
                    target + manager + result, manager + result, target + result,
                    prefix + pid + done, good + good, good + cmd, good + pid, good + done,
                    good + manager, good + target, good.replace(b'\\init', b'init'),
                    good.replace(cmd, cmd[:-2] + b' quiet\r\n'),
                    good.replace(cmd, cmd[:-2] + b' \r\n'),
                    good.replace(b'initrd', b'init\x1b[0mrd'),
                    good.replace(b'initrd', b'init\rrd')):
            self.assertFalse(compare.service(bad), bad)

    def test_mounts(self):
        done = b'FORM CONTROL DONE\n'
        lines = [f'MOUNT {k}={v % (1 << 64):016x}\n'.encode() for k, v in compare.MOUNTS.items()]
        out = b''.join(lines)
        self.assertEqual(compare.mounts(out + done), compare.MOUNTS)
        self.assertEqual(compare.mounts(out + done)['proc_create'], -2)
        self.assertNotEqual(compare.mounts(out.replace(b'fffffffe', b'00000000') + done), compare.MOUNTS)
        for bad in (out, done + out, out + done * 2, out + lines[1] + done, out + done + lines[1],
                    out.replace(lines[4], lines[3]) + done, out.replace(b'MOUNT run=', b'RUN run=') + done):
            with self.assertRaises(ValueError):
                compare.mounts(bad)

    def test_mount_observer(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            root = guest_build.snapshot(work)
            image = efi.mount_observer(root, work)
            self.assertEqual(image, (work / 'boot.elf').read_bytes())
            self.assertFalse((work / 'boot.elf').stat().st_mode & 0o111)
            parts = [(work / 'checked' / (m + '.s')).read_bytes()
                     for m in ('MountEntry', 'MountProbe')]
            report = (work / 'boot.work').read_bytes()
            for old, new in [(b'ops=xQz', b'ops=xRz'), (b'ciixZ', b'ciiiZ'),
                             (b'raw statMount module=1 pc=14', b'raw statMount module=1 pc=13')]:
                with self.subTest(old=old):
                    self.assertIn(old, report)
                    with self.assertRaisesRegex(ValueError, 'wrong boot'):
                        efi._work('MountContract', parts, report.replace(old, new, 1))
            with self.assertRaisesRegex(ValueError, 'wrong boot'):
                efi._work('BootContract', parts, report)
            efi._work('MountContract', parts, report)

            # Change getpid to getuid without changing the call shape. Only
            # refresh the source pin; the observation plan is independent.
            src = Path(__file__).resolve().parent
            stage = work / 'bad'
            stage.mkdir()
            for name in ('MountEntry', 'MountProbe', 'MountContract', 'MountPlans',
                         'SleepLayout', 'XpsWords'):
                shutil.copy(src / (name + '.form'), stage)
            item = stage / 'MountProbe.form'
            self.assertEqual(item.read_text().count('pid = call raw 39 '), 1)
            item.write_text(item.read_text().replace('pid = call raw 39 ', 'pid = call raw 102 '))
            profile = stage / 'MountContract.form'
            profile.write_text(profile.read_text().replace(closure(src, 'MountProbe'),
                                                          closure(stage, 'MountProbe')))
            pin = '2:' + efi.digest(profile.read_bytes()) + ' MountEntry MountProbe'
            res = subprocess.run([root / 'form', '--assembly', '--architecture', pin,
                                  'MountProbe.form', 'bad.s'], cwd=stage, capture_output=True, timeout=30)
            self.assertEqual(res.returncode, 1)
            self.assertIn(b'ArchFlow_observe', res.stderr + res.stdout)
            self.assertFalse((stage / 'bad.s').exists())

    def test_sockets(self):
        done = b'FORM CONTROL DONE\n'
        lines = [f'SOCKET {k}={v:016x}\n'.encode() for k, v in compare.SOCKETS.items()]
        out = b''.join(lines)
        self.assertEqual(compare.sockets(out + done), compare.SOCKETS)
        missing_event = out.replace(lines[-1], b'SOCKET event=0000000000000000\n')
        self.assertNotEqual(compare.sockets(missing_event + done), compare.SOCKETS)
        for bad in (out, done + out, out + done * 2, out + lines[1] + done, out + done + lines[1],
                    out.replace(lines[4], lines[3]) + done, out.replace(b'event=', b'event=0') + done):
            with self.assertRaises(ValueError):
                compare.sockets(bad)

    def test_desktop(self):
        for name, count in [('wayland', 2048), ('x11', 768), ('gtk', 4096)]:
            signature = compare.DESKTOP[name][1]
            end = b'\nDESKTOP status=0\nFORM CONTROL DONE\n'
            output = signature + end
            parse = lambda data: compare.rendering(data, signature)
            self.assertEqual(parse(b'Linux boot\r\n' + output.replace(b'\n', b'\r\n'))['pixels'], count)
            for bad in (output[1:], output[:-1], output + output, output + signature,
                        signature + b'\n' + output, end + signature, signature + b'\nother' + end,
                        signature + b' stale' + end, signature + end.replace(b'=0', b'=1'),
                        output.replace(b'2048', b'2047') if name == 'gtk' else
                        output.replace(str(count).encode(), str(count - 1).encode())):
                with self.assertRaises(ValueError):
                    parse(bad)

    def test_gtk_receipt(self):
        signature = b'GTK3 display=:17 clicked=1 changed=1 64x32 initial=2048 updated=2048 ok'
        self.assertEqual(compare.DESKTOP['gtk'][1], signature)
        output = signature + b'\nDESKTOP status=0\nFORM CONTROL DONE\n'
        for field in (b'display=:17', b'clicked=1', b'changed=1', b'64x32',
                      b'initial=2048', b'updated=2048'):
            with self.subTest(field=field), self.assertRaises(ValueError):
                compare.rendering(output.replace(field, field[:-1] + b'0'), signature)
        for extra in (b'GTK3 timeout', b'GTK3 updated pixels failed', compare.desktop.X11):
            with self.assertRaises(ValueError):
                compare.rendering(extra + b'\n' + output, signature)

    def test_gtk_plain_carrier(self):
        files = {'/init': b'fixture'}
        archive = compare.linux_control.newc(files)
        with patch.object(compare.linux_control, 'zstd', side_effect=AssertionError):
            self.assertEqual(compare.carrier('gtk', files, None), (archive, None))

    def test_required_fields(self):
        done = b'FORM CONTROL DONE\n'
        for name, prefix in [('devices', 'DEVICE'), ('notices', 'NOTICE'),
                             ('tty', 'TTY'), ('locks', 'LOCK'),
                             ('groups', 'GROUP'), ('routes', 'ROUTE'), ('runtime', 'RUNTIME'),
                             ('firmware', 'FW'), ('handoff', 'NX'), ('protocols', 'IO')]:
            _, _, parse, expected = compare.PROBES[name]
            lines = [f'{prefix} {k}={v:016x}\n'.encode() for k, v in expected.items()]
            out = b''.join(lines)
            self.assertEqual(parse(out + done), expected)
            for row in lines:
                with self.assertRaises(ValueError):
                    parse(out.replace(row, b'') + done)
                self.assertNotEqual(parse(out.replace(row, row[:-2] + b'f\n') + done), expected)

    def test_route_bar(self):
        fields = list(compare.ROUTES)
        mount = fields.index('cover')
        self.assertEqual(fields[mount:mount+3], ['cover', 'pinned', 'alias'])
        self.assertEqual(compare.ROUTES['pinned'], 1)
        i = fields.index('frame')
        self.assertEqual(fields[i:i+3], ['frame', 'bar', 'empty'])
        self.assertEqual((compare.ROUTES['frame'], compare.ROUTES['bar']), (0, 0))
        keys = (*list(compare.scanout._LETTERS)[:3], next(iter(compare.scanout._ARROWS)))
        challenge = compare.scanout.packed(keys)
        for bar in (0x80000000, 0xc0000000):
            expected = dict(compare.ROUTES, frame=1, bar=0, ready=1, keys=challenge)
            row = f'ROUTE bar={0:016x}\n'.encode()
            data = b''.join(f'ROUTE {k}={v:016x}\n'.encode() for k, v in expected.items())
            data += b'FORM CONTROL DONE\n'
            self.assertEqual(compare.routes(data), expected)
            for bad in (b'', row * 2, row.replace(b'bar=', b'BAR='), row.replace(b'bar=', b'bar ='),
                        row[:-2] + b'\n', row + b'ROUTE unexpected=0000000000000000\n'):
                with self.assertRaises(ValueError):
                    compare.routes(data.replace(row, bad))
            screen = dict(bar=bar, injected=challenge)
            with patch.object(compare.scanout, 'keyset', return_value=keys), \
                    patch.object(compare.linux_control, 'boot_display') as linux, \
                    patch.object(compare.efi_guest, 'boot_display') as form:
                def check():
                    return compare.check_display(None, None, None, None, b'', b'', bar=bar)

                linux.return_value = data, screen
                form.return_value = 0, data, b'', b'', screen.copy()
                result, failures = check()
                self.assertEqual(failures, [])
                for side in ('linux', 'form'):
                    self.assertEqual(result[side], expected)
                for boot in (linux, form):
                    self.assertEqual(boot.call_args.kwargs['expected_bar'], bar)
                pin = b'ROUTE pinned=0000000000000001\n'
                denied = data.replace(pin, b'ROUTE pinned=0000000000000000\n')
                form.return_value = 0, denied, b'', b'', screen.copy()
                self.assertEqual(check()[1], ['display.pinned: Linux=1 Form=0'])
                for wrong in (0x80000000, 0xc0000000):
                    stale = data.replace(row, f'ROUTE bar={wrong:016x}\n'.encode())
                    form.return_value = 0, stale, b'', b'', screen.copy()
                    self.assertIn('display: guest framebuffer or evdev ABI mismatch', check()[1])
                    linux.return_value = stale, screen
                    with self.assertRaisesRegex(RuntimeError, 'Linux display control failed'):
                        check()
                    linux.return_value = data, screen

    def test_frame_flow(self):
        src = Path(__file__).resolve().parent
        self.assertIn('string barKey "ROUTE bar="', (src / 'FrameProbe.form').read_text().splitlines())
        cases = [('p = p + 16', 'p = p + 24'), ('bar = 0', 'bar = 1'),
                 ('bar = load64 p', 'bar = load32 p')]
        self._route_flow('FrameProbe', 'frame', cases)

    def test_bind_pinned_flow(self):
        cwd = '18446744073709551516'
        operations = [('82 s t 0 0 0', '82 t s 0 0 0'),
                      (f'316 {cwd} s {cwd} t 2', f'316 {cwd} s {cwd} t 0'),
                      ('87 t 0 0 0 0', '87 s 0 0 0 0')]
        cases = []
        for call, wrong in operations:
            op = f'r = call raw {call}'
            cases.append((op, f'r = call raw {wrong}'))
            cases.append((op + '\nr = r + 16', op + '\nr = r + 17'))
        self._route_flow('FileBindProbe', 'bindPinned', cases)

    def _route_flow(self, module, proof, cases):
        src = Path(__file__).resolve().parent
        modules = ('RouteEntry', 'RouteProbe', 'WatchProbe', 'FrameProbe', 'MemberProbe',
                   'FileBindProbe', 'KeyProbe', 'AckProbe', 'FsProbe')
        profile = (src / 'RouteContract.form').read_text()
        self.assertEqual(tuple(line.split()[1] for line in profile.splitlines()
                               if line.startswith('module ')), modules)
        original = closure(src, module)
        self.assertEqual(profile.count(original), 1)
        for old, new in cases:
            with self.subTest(old=old), tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
                stage = Path(d)
                for name in (*modules, 'SleepLayout', 'XpsWords',
                             *(m.removesuffix('Probe') + 'Plans' for m in modules[1:])):
                    shutil.copy(src / (name + '.form'), stage)
                item = stage / f'{module}.form'
                self.assertEqual(item.read_text().count(old), 1)
                item.write_text(item.read_text().replace(old, new))
                contract = stage / 'RouteContract.form'
                contract.write_text(profile.replace(original, closure(stage, module)))
                pin = '2:' + efi.digest(contract.read_bytes()) + ' ' + ' '.join(modules)
                res = subprocess.run([src.parents[1] / 'form', '--assembly', '--architecture', pin,
                                      item.name, 'bad.s'], cwd=d, capture_output=True, timeout=30)
                self.assertEqual(res.returncode, 1)
                self.assertIn(f'ArchFlow_{proof}'.encode(), res.stderr + res.stdout)
                self.assertFalse((stage / 'bad.s').exists())

    def test_group_notice_law(self):
        # A matched change to the machine plan and probe must still fail
        # at the independently stated notification predicate.
        src = Path(efi.__file__).resolve().parent
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            stage = Path(tmp)
            for name in ('GroupEntry', 'GroupProbe', 'GroupContract', 'GroupPlans',
                         'SleepLayout', 'XpsWords'):
                shutil.copy(src / (name + '.form'), stage)
            for name, old, new in (
                    ('GroupProbe.form', 'mask != 2 goto miss', 'mask != 3 goto miss'),
                    ('GroupPlans.form', 'eq mask (lit 0x2) (raw', 'eq mask (lit 0x3) (raw')):
                path = stage / name
                data = path.read_text()
                self.assertEqual(data.count(old), 1)
                path.write_text(data.replace(old, new))
            profile = stage / 'GroupContract.form'
            old = closure(src, 'GroupProbe')
            self.assertEqual(profile.read_text().count(old), 1)
            profile.write_text(profile.read_text().replace(old, closure(stage, 'GroupProbe')))
            pin = '2:' + efi.digest(profile.read_bytes()) + ' GroupEntry GroupProbe'
            res = subprocess.run([src.parents[1] / 'form', '--assembly', '--architecture', pin,
                                  'GroupProbe.form', 'bad.s'], cwd=stage, capture_output=True, timeout=30)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn(b'declaration groupNoticeGate failed type checking', res.stderr + res.stdout)
            self.assertFalse((stage / 'bad.s').exists())

    def test_tmpfs_quota(self):
        mounts = b'RUNTIME mounts=0000000000000001\r\n'
        fs = b'RUNTIME fs=0000000000000001\r\n'
        done = b'FORM CONTROL DONE\r\n'

        def receipt(pages, blocks):
            rows = f'RUNFS pages={pages:016x}\r\nRUNFS blocks={blocks:016x}\r\n'.encode()
            return mounts + rows + fs + done

        # The measured Linux fixtures span each possible remainder. Form's
        # measured 1,536 MiB case is not divisible by five either.
        for pages, floor, ceiling in ((370615, 74123, 74123), (370359, 74071, 74072),
                                      (370103, 74020, 74021), (369847, 73969, 73970),
                                      (369591, 73918, 73919), (376684, 75336, 75337)):
            for linux, expected in ((False, floor), (True, ceiling)):
                with self.subTest(pages=pages, linux=linux):
                    self.assertEqual(compare.tmpfs_quota(receipt(pages, expected), linux=linux),
                                     dict(pages=pages, blocks=expected))
                    for wrong in (expected - 1, expected + 1):
                        with self.assertRaises(ValueError):
                            compare.tmpfs_quota(receipt(pages, wrong), linux=linux)
        good = receipt(370615, 74123)
        _, pages, blocks, _, _ = good.splitlines(keepends=True)
        for bad in (mounts + fs + done, good.replace(blocks, b''), good.replace(pages, b''),
                    good.replace(pages, pages * 2), good.replace(pages + blocks, blocks + pages),
                    pages + blocks + mounts + fs + done, mounts + fs + pages + blocks + done,
                    good + blocks, good.replace(blocks, b'') + blocks, good[:-2],
                    receipt(9, 2), receipt(393217, 78644)):
            with self.assertRaises(ValueError):
                compare.tmpfs_quota(bad, linux=True)

    def test_runtime_quota_law(self):
        # Paired changes must fail at the named independent law, not just
        # at a stale source pin or a mismatched flow.
        self._runtime_law('runtimeFifth', ('v = v / 5', 'v = v / 4'),
                          ('quot (shr bytes (lit 0xc)) (lit 0x5) ret',
                           'quot (shr bytes (lit 0xc)) (lit 0x4) ret'))
        self._runtime_law('runtimeBounds', ('high = pages + 4', 'high = pages + 5'),
                          ('quot (plus pages (lit 0x4))', 'quot (plus pages (lit 0x5))'))
        self._runtime_law('runtimeBounds', ('r = call record key blocks', 'r = call record key low'),
                          ('record kblocks blocks', 'record kblocks low'))

    def _runtime_law(self, law, source, plan):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            stage = Path(tmp)
            efi._runtime_sources(stage)
            original = closure(stage, 'RuntimeProbe')
            for name, (old, new) in (('RuntimeProbe', source), ('RuntimePlans', plan)):
                path = stage / (name + '.form')
                data = path.read_text()
                self.assertEqual(data.count(old), 1)
                path.write_text(data.replace(old, new))
            profile = stage / 'RuntimeContract.form'
            data = profile.read_text()
            self.assertEqual(data.count(original), 1)
            profile.write_text(data.replace(original, closure(stage, 'RuntimeProbe')))
            pin = '2:' + efi.digest(profile.read_bytes()) + ' RuntimeEntry RuntimeProbe'
            res = subprocess.run([guest_build.ROOT / 'form', '--assembly', '--architecture', pin,
                                  'RuntimeProbe.form', 'bad.s'], cwd=tmp, capture_output=True, timeout=30)
            self.assertEqual(res.returncode, 1)
            self.assertIn(f'declaration {law} failed type checking'.encode(), res.stderr + res.stdout)
            self.assertFalse((stage / 'bad.s').exists())

    def test_observer(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            root = guest_build.snapshot(work)
            route_extra = ('WatchProbe', 'FrameProbe', 'MemberProbe', 'FileBindProbe', 'KeyProbe',
                           'AckProbe', 'FsProbe')
            probes = [('Socket', efi.socket_observer, 'receive', 14),
                      ('Device', efi.device_observer, 'attach', 14),
                      ('Notice', efi.notice_observer, 'raw', 5),
                      ('Lock', efi.lock_observer, 'raw', 5),
                      ('Group', efi.group_observer, 'raw', 5),
                      ('Route', efi.route_observer, 'raw', 5),
                      ('Runtime', efi.runtime_observer, 'attach', 14)]
            for stem, observer, entry, pc in probes:
                with self.subTest(probe=stem), tempfile.TemporaryDirectory(dir=tmp) as d:
                    directory = Path(d)
                    data = observer(root, directory)
                    self.assertEqual(data, (directory / 'boot.elf').read_bytes())
                    self.assertFalse((directory / 'boot.elf').stat().st_mode & 0o111)
                    parts = [(directory / 'checked' / (stem + unit + '.s')).read_bytes()
                             for unit in ('Entry', 'Probe')]
                    report = (directory / 'boot.work').read_bytes()
                    if stem == 'Route':
                        for name in route_extra:
                            with self.assertRaisesRegex(ValueError, 'wrong boot'):
                                efi._work('RouteContract', parts, report)
                            parts.append((directory / f'checked/{name}.s').read_bytes())
                        efi._work('RouteContract', parts, report)
                    # Changing one opcode, deleting the syscall effect or moving
                    # the exported adapter must all invalidate the linked witness.
                    export = f'raw {entry} module=1 pc='.encode()
                    for old, new in [(b'ops=xQz', b'ops=xRz'), (b'xt\nraw ', b'it\nraw '),
                                     (export + str(pc).encode(), export + str(pc - 1).encode())]:
                        with self.subTest(old=old):
                            self.assertIn(old, report)
                            with self.assertRaisesRegex(ValueError, 'wrong boot'):
                                efi._work(stem + 'Contract', parts, report.replace(old, new, 1))
                    with self.assertRaisesRegex(ValueError, 'wrong boot'):
                        efi._work('MountContract', parts, report)
                    efi._work(stem + 'Contract', parts, report)
            data = efi.observer(root, work)
            self.assertEqual(data, (work / 'boot.elf').read_bytes())
            self.assertFalse((work / 'boot.elf').stat().st_mode & 0o111)
            src = Path(__file__).resolve().parent
            for stem, file, old, new, proof in [
                ('Boot', 'BootProbe', 'call raw 102', 'call raw 104', 'observe'),
                ('Boot', 'BootProbe', 'pid != 1', 'pid != 2', 'observe'),
                ('Boot', 'BootPlans', 'sys (lit 0x66)', 'sys (lit 0x68)', 'observe'),
                # Passing the address of tv_nsec makes Linux PID 1 exit before serial drain.
                ('Mount', 'MountProbe', 'call raw 35 p', 'p = p + 8\ncall raw 35 p', 'observe'),
                ('Socket', 'SocketProbe', 'call raw 35 p', 'p = p + 8\ncall raw 35 p', 'observe'),
                ('Socket', 'SocketProbe', 'receive b buf 4 2', 'receive b buf 4 0', 'delivery'),
                ('Socket', 'SocketProbe', 'if r != busy', 'if r == busy', 'names'),
                ('Device', 'DeviceProbe', 'if r != missing', 'if r == missing', 'expired'),
                ('Device', 'DeviceProbe', '0x2a0000', '0x20000', 'observe'),
                ('Notice', 'NoticeProbe', 'store64 mask 512', 'store64 mask 256', 'signals'),
                ('Notice', 'NoticeProbe', 'fd wd 32768', 'fd wd 2', 'changes'),
                ('Tty', 'TtyProbe', '16 fd 2150388778 buf', '16 fd 21505 buf', 'extended'),
                ('Tty', 'TtyProbe', '16 fd 2150388778 0', '16 fd 2150388778 1', 'finish'),
                ('Lock', 'LockProbe', '325 p 4096 1 0', '325 p 4096 0 0', 'fault'),
                ('Lock', 'LockProbe', 'v != 257', 'v != 1', 'span'),
                ('Lock', 'LockProbe', '302 0 7 pair previous', '302 0 8 pair previous', 'nofile'),
                ('Lock', 'LockProbe', '72 1 0 3 0', '72 1 0 2 0', 'nofile'),
                ('Lock', 'LockProbe', '33 7 7 0 0', '33 1 7 0 0', 'nofile'),
                ('Lock', 'LockProbe', 'store64 pair 0', 'store64 pair 1', 'nofile'),
                ('Route', 'RouteProbe', '270 12', '270 13', 'options'),
                ('Route', 'RouteProbe', '50397202', '50397203', 'dump'),
                ('Route', 'RouteProbe', 'buf 2 18', 'buf 2 19', 'peek'),
                ('Route', 'WatchProbe', '18446744073709551605', '18446744073709551604', 'watchDup'),
                ('Route', 'WatchProbe', 'r != 80', 'r != 81', 'watchMove'),
                ('Route', 'WatchProbe', 'watchReady ep fd 10', 'watchReady ep fd 2', 'watchMount'),
                ('Route', 'FrameProbe', 'w < 640', 'w < 639', 'frameCheck'),
                ('Route', 'FrameProbe', 'off + 128', 'off + 124', 'frameCard_rowLoop'),
                ('Route', 'FrameProbe', 'v = 224 - i', 'v = 225 - i', 'frameFill_pixel'),
                ('Route', 'MemberProbe', '55 fd 270 9 p q', '55 fd 270 8 p q', 'memberList'),
                ('Route', 'MemberProbe', '1073743104', '1280', 'groups'),
                ('Route', 'FileBindProbe', 'raw 165 p target 0 4096', 'raw 165 p target 0 4097', 'bindCover'),
                ('Route', 'FileBindProbe', 'raw 166 t 2', 'raw 166 t 0', 'fileBind'),
                ('Route', 'FileBindProbe', 'raw 166 t 0 0 0 0\nr = r + 16', 'raw 166 t 0 0 0 0\nr = r + 17', 'fileBind'),
                ('Route', 'FileBindProbe', 'fd / 100', 'fd / 101', 'bindDigits'),
                ('Route', 'KeyProbe', 'if r != 17 goto bad', 'if r != 18 goto bad', 'keyIdentify'),
                ('Route', 'KeyProbe', 'up != down', 'up == down', 'keyCollect_pair'),
                ('Route', 'KeyProbe', 'if r != 0 goto synBad', 'if r != 1 goto synBad', 'keyChange'),
                ('Route', 'AckProbe', 'ackRead fd port 302 0 60', 'ackRead fd port 303 0 60', 'ackFifo'),
                ('Route', 'FileBindProbe', 'raw 2 t 512 0 0 0', 'raw 2 t 0 0 0 0', 'roDeny'),
                ('Route', 'MemberProbe', 'if r < 34 goto bad', 'if r < 33 goto bad', 'ueReceive'),
                ('Route', 'FsProbe', '431 dupfd 6 0 0 0', '431 fd 6 0 0 0', 'fsObserve'),
                ('Route', 'FsProbe', '432 fd 1 14 0 0', '432 fd 1 12 0 0', 'fsObserve'),
                ('Route', 'FsProbe', 'if n < 2 goto bad', 'if n < 1 goto bad', 'fsPidOne'),
                ('Group', 'GroupProbe', 'if tag != wd goto miss', 'if tag == wd goto miss', 'groupNotice'),
                ('Group', 'GroupProbe', 'if mask != 2 goto miss', 'if mask != 3 goto miss', 'groupNotice'),
                ('Group', 'GroupProbe',
                 'key = addr kleave\nr = call record key 1\nif r != 0 goto refuse\nr = call groupNotice notify wd',
                 'key = addr kleave\nr = call record key 1\nif r != 0 goto refuse\nr = call groupNotice wd notify', 'observe'),
                ('Group', 'GroupProbe', 'pid != again', 'pid == again', 'pressure'),
                ('Group', 'GroupProbe', 'busyCode = 0 -% 16', 'busyCode = 0 -% 2', 'delegateIds'),
                ('Group', 'GroupProbe', 'fd text 1 0', 'fd text 0 0', 'migrate'),
                ('Runtime', 'RuntimeProbe', 'fetch path b 38', 'fetch path a 38', 'identity'),
                ('Runtime', 'RuntimeProbe', 'b != 52', 'b != 53', 'canonical'),
                ('Runtime', 'RuntimeProbe', 'b != 45', 'b != 46', 'canonical_checkByte'),
                ('Runtime', 'RuntimeProbe', 'call raw 99 buf', 'call raw 98 buf', 'runQuota'),
                ('Runtime', 'RuntimeProbe', 'load32 buf 104', 'load32 buf 100', 'runQuota'),
                ('Runtime', 'RuntimeProbe', 'bytes > 0x60000000', 'bytes > 0x80000000', 'runQuota'),
                ('Runtime', 'RuntimeProbe', 'bytes & 4095', 'bytes & 4094', 'runQuota'),
                ('Runtime', 'RuntimeProbe', 'v != 4096', 'v != 4095', 'available'),
                ('Runtime', 'RuntimeProbe', 'v != quota', 'v == quota', 'available'),
                ('Runtime', 'RuntimeProbe', 'p = buf + 24', 'p = buf + 16', 'available'),
                ('Runtime', 'RuntimeProbe', 'p = buf + 32', 'p = buf + 24', 'available'),
                ('Runtime', 'RuntimeProbe', 'before < 2', 'before < 1', 'observe'),
                ('Runtime', 'RuntimeProbe', 'before - 2', 'before - 1', 'observe'),
                ('Runtime', 'RuntimeProbe', 'available before v', 'available before before', 'observe'),
            ]:
                with self.subTest(old=old), tempfile.TemporaryDirectory(dir=tmp) as d:
                    stage = Path(d)
                    if stem == 'Runtime':
                        efi._runtime_sources(stage)
                    else:
                        for name in (stem+'Entry', stem+'Probe', stem+'Contract', stem+'Plans',
                                     'SleepLayout', 'XpsWords'):
                            shutil.copy(src / (name + '.form'), stage)
                    if stem == 'Route':
                        for name in route_extra:
                            shutil.copy(src / (name + '.form'), stage)
                            shutil.copy(src / (name.removesuffix('Probe') + 'Plans.form'), stage)
                    item = stage / (file + '.form')
                    self.assertIn(old, item.read_text())
                    item.write_text(item.read_text().replace(old, new))
                    profile = stage / (stem + 'Contract.form')
                    module = file if file in route_extra else stem + 'Probe'
                    profile.write_text(profile.read_text().replace(closure(src, module),
                                                                  closure(stage, module)))
                    pin = '2:' + efi.digest(profile.read_bytes()) + f' {stem}Entry {stem}Probe'
                    if stem == 'Route':
                        pin += ' ' + ' '.join(route_extra)
                    res = subprocess.run([root / 'form', '--assembly', '--architecture', pin,
                                          module + '.form', 'bad.s'], cwd=d, capture_output=True, timeout=30)
                    self.assertNotEqual(res.returncode, 0)
                    self.assertIn(('ArchFlow_' + proof).encode(), res.stderr + res.stdout)
                    self.assertFalse((stage / 'bad.s').exists())


if __name__ == '__main__':
    unittest.main()
