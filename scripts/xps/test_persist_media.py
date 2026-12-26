"""Cold boots of sealed EFI guests. The only writable drive is a fresh private file.

No input paths, device nodes, user applications, KVM, network or live volumes.
This exercises /persist on a dedicated second namespace, not a writable root.
"""
from hashlib import sha256
import os
from pathlib import Path
import secrets
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import arch_userspace, compare, efi_guest, guest_build, persist_format, persist_rows, root_media
else:
    import arch_userspace, compare, efi_guest, guest_build, persist_format, persist_rows, root_media


_BANNER = b'Form Kernel: x86_64\n'
_BAD = (126, b'', b'', _BANNER + b'Form Kernel: invalid boot data\n')
_WRITER = b'FORM PV WRITTEN\n'
_DATA = 'file=persist.raw,format=raw,if=none,id=data,cache=writethrough'
_FAULT_DATA = _DATA.replace('file=', 'file=blkdebug:eio.conf:')
_EIO = b'qemu-system-x86_64: aio failed: Input/output error\n'
_SHELL = b'#!/bin/sh\nset -eu\numask 022\n'


_WRITE_BODY = b'''test -d /persist
/usr/bin/cat /proof > /persist/token
/usr/bin/cat /testfile > /persist/data
printf 'FORM PV WRITTEN\\n'
'''


def _command(*, designated):
    # Retain the system disk's exact disposable overlay and default machine
    # isolation. Unlike NS1, NS2 must survive until this process reads it.
    if type(designated) is not bool:
        raise ValueError('invalid controller designation')
    cmd = efi_guest._qemu()
    suffix = efi_guest.NVME
    if tuple(cmd[-len(suffix):]) != suffix or suffix[:2] != (
            '-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on'):
        raise ValueError('unexpected Q35 drive topology')
    serial = 'FORMTCG-VOLUME-00001' if designated else 'FORMTCG-VOLUME-00002'
    return [*cmd[:-len(suffix)], *suffix[:2],
            '-drive', _DATA,
            '-device', f'nvme,serial={serial},id=ctrl,bus=pcie.0,addr=0x5',
            '-device', 'nvme-ns,drive=boot,bus=ctrl,nsid=1,bootindex=1',
            '-device', 'nvme-ns,drive=data,bus=ctrl,nsid=2']


def _disturb(d, cmd, scenario):
    """Only the fixed synthetic namespace is eligible for throttling or EIO."""
    target = _DATA
    if cmd.count(target) != 1 or cmd != _command(designated=True):
        raise ValueError('unrecognized test disk assignment')
    index = cmd.index(target)
    if scenario in ('slow-2', 'slow-5'):
        cmd[index] += ',iops_wr=' + ('2' if scenario == 'slow-2' else '5')
    elif scenario in ('second-page', 'header'):
        # Both faults are for an epoch-2 -> epoch-3 transition (slot 1).
        # blkdebug numbers sectors in 512-byte units, not NVMe pages.
        pos = (2 * persist_format.BANK + persist_format.PAGE if scenario == 'second-page'
               else 2 * persist_format.PAGE)
        with (d / 'eio.conf').open('x', encoding='ascii') as config:
            config.write(f'[inject-error]\nevent = "write_aio"\nerrno = "5"\nsector = "{pos // 512}"\n')
        cmd[index] = _FAULT_DATA
    else:
        raise ValueError('unknown I/O test')


def _completed(d, cmd):
    proc = subprocess.run(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)},
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=270)
    # A sector fault must reach the device. Require exactly one matching
    # emulator diagnostic in addition to the failed guest receipt, changed
    # sectors and independent cold readback checked by the caller.
    expected = b''
    if _FAULT_DATA in cmd:
        fault = _command(designated=True)
        fault[fault.index(_DATA)] = _FAULT_DATA
        if cmd != fault:
            raise ValueError('unexpected fault topology')
        expected = _EIO
    if proc.stderr != expected or proc.stdout:
        raise ValueError(f'unexpected emulator output: {proc.stderr[-512:]!r}')
    return proc.returncode


def _serial(d):
    serial = (d / 'serial').read_bytes()
    if (b'BdsDxe: starting Boot' not in serial or b'/NVMe(' not in serial
            or b'Exception' in serial or b'failed to' in serial):
        raise ValueError('no clean EFI namespace boot')


def _reject_companions(work, loader, flat, tree):
    """No ordinary disk may be hidden by the exception for one exact anchor."""
    initial = persist_format.initial()
    for reason, offset in (('ordinary second disk', 0), ('nonzero last anchor byte', 4095),
                           ('second private companion', None)):
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            d = Path(tmp)
            tree.populate(d, efi_guest.application(d, loader, flat, tree.archive))
            cmd = _command(designated=True)
            fixture = bytearray(initial)
            if offset is not None:
                fixture[offset] ^= 1
            disks = {'persist.raw': fixture}
            if offset is None:
                disks['duplicate.raw'] = initial
                cmd.extend(['-drive', 'file=duplicate.raw,format=raw,if=none,id=copy,cache=writethrough',
                            '-device', 'nvme-ns,drive=copy,bus=ctrl,nsid=3'])
            for name, data in disks.items():
                with (d / name).open('xb') as f:
                    f.write(data)
            code = _completed(d, cmd)
            _serial(d)
            for name, data in disks.items():
                with (d / name).open('rb') as f:
                    if f.read(len(data) + 1) != data:
                        raise ValueError('ambiguous volume modified')
            with (d / 'wire').open('rb') as f:
                wire = f.read(2)
            try:
                efi_guest.decode(wire, code)
            except efi_guest.RootRejected as exc:
                if exc.reason != 'firmware disk':
                    raise
            else:
                raise ValueError('ambiguous device set accepted')
            print('Rejected before supervisor:', reason, flush=True)


def _boot(work, loader, supervisor, carrier, before, *, designated=True, short=False, tree=None,
          scenario=None):
    if type(before) is not bytes or len(before) != persist_format.SIZE:
        raise ValueError('expected an in-memory test volume')
    if scenario is not None and (not designated or short or tree is not None):
        raise ValueError('conflicting disk scenario')
    if tree is None:
        initrd, expanded = carrier
    else:
        if carrier is not None or short or not designated:
            raise ValueError('expected a direct root and a designated volume')
        initrd, expanded = tree.archive, None
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        image = efi_guest.application(d, loader, supervisor, initrd, expanded=expanded)
        if tree is None:
            efi_guest._bls(d, image, initrd)
        else:
            tree.populate(d, image)
        data = d / 'persist.raw'
        fixture = before[:len(before) // 2] if short else before
        with data.open('xb') as f:
            f.write(fixture)
        cmd = _command(designated=designated)
        if scenario is not None:
            _disturb(d, cmd, scenario)
        if tree is not None:
            seconds = min(600, 90 + len(initrd) // (128 << 10))
            live = efi_guest.live_console.collect(d, cmd, seconds)
        else:
            code = _completed(d, cmd)
        _serial(d)
        with data.open('rb') as f:
            after = f.read(len(fixture) + 1)
        if len(after) != len(fixture) or (short and after != fixture):
            raise ValueError('changed namespace size or invalid geometry accepted')
        if tree is not None:
            return live, after
        with (d / 'wire').open('rb') as f:
            wire = f.read((4 << 20) + 1)
        if len(wire) > 4 << 20:
            raise ValueError('output exceeds bound')
        return efi_guest.decode(wire, code), after


def _check(result, status, output):
    tail = f'\nForm Kernel: exit {status:#x} \n'.encode('ascii')
    if result != (status, output, b'', _BANNER + tail):
        code, out, err, log = result
        raise ValueError(f'unexpected cold receipt: {code}, {len(out)} bytes, '
                         f'{out[-64:]!r} {err[-128:]!r} {log[-128:]!r}')


def exercise(work, loader, flat):
    files = arch_userspace.files()
    token = secrets.token_hex(16).encode('ascii') + b'\n'
    # More than sixteen pages, a non-page tail and embedded zero bytes.
    payload = secrets.token_bytes(19 * 4096 + 31)
    zero = persist_format.initial()
    epoch, body = persist_format.read(zero)
    persist_rows.check(body, {})
    if epoch != 1:
        raise ValueError('unexpected initial epoch')

    def archive(script, **extra):
        content = {**files, '/init': _SHELL + script, **extra}
        return compare.carrier('persistent', content, work)

    create = archive(_WRITE_BODY, **{'/proof': token, '/testfile': payload})
    result, first = _boot(work, loader, flat, create, zero)
    _check(result, 0, _WRITER)
    epoch, body = persist_format.transition(zero, first)
    persist_rows.check(body, {b'/persist/token': token, b'/persist/data': payload})
    print('Durable snapshot', epoch, len(body), sha256(first).hexdigest(), flush=True)

    # No copy of either challenge in the second initrd or in writable VM
    # state other than the exact NS2 bytes inspected above.
    replace = archive(b'''/usr/bin/cat /persist/token
/usr/bin/cat /persist/data
printf 'second\\n' > /persist/data
''')
    if token in replace[1] or payload in replace[1]:
        raise ValueError('cold archive contains expected answer')
    result, second = _boot(work, loader, flat, replace, first)
    _check(result, 0, token + payload)
    epoch, body = persist_format.transition(first, second)
    persist_rows.check(body, {b'/persist/token': token, b'/persist/data': b'second\n'})
    print('Cold read and replace', epoch, len(body), sha256(second).hexdigest(), flush=True)

    abort = archive(b'''/usr/bin/cat /persist/token /persist/data
printf 'not committed\\n' > /persist/data
exit 7
''')
    result, final = _boot(work, loader, flat, abort, second)
    _check(result, 7, token + b'second\n')
    if final != second:
        raise ValueError('failed process auto-committed')
    print('Abort preserved the prior epoch', flush=True)

    absent = archive(b'''test ! -e /persist
printf 'NO VOLUME\\n'
''')
    result, untouched = _boot(work, loader, flat, absent, second, designated=False)
    _check(result, 0, b'NO VOLUME\n')
    if untouched != second:
        raise ValueError('unrequested namespace changed')
    try:
        _boot(work, loader, flat, absent, second, short=True)
    except efi_guest.RootRejected as exc:
        if exc.reason != 'persistent namespace':
            raise
    else:
        raise ValueError('short namespace did not fail firmware admission')
    print('Other serial skipped; wrong size rejected', flush=True)

    # After two commits bank one is current. Never roll back to the
    # older complete version on corrupted new data or a bad descriptor.
    start = persist_format.BANK * 2
    for name, offset in (('anchor', 0), ('old header', 4096 + 32),
                         ('current header', 8192 + 32), ('payload', start + 8),
                         ('padding', start + len(body))):
        damaged = bytearray(second)
        damaged[offset] ^= 1
        before = bytes(damaged)
        result, after = _boot(work, loader, flat, absent, before)
        if result != _BAD or before != after:
            raise ValueError(f'bad volume not rejected before /init: {name} {result[0]}')
        print('Rejected before /init:', name, flush=True)


def disturbances(work, loader, flat):
    """Replay delayed successes, then force failures on two different writes."""
    page = persist_format.PAGE
    archive = arch_userspace.files()
    # Five or fewer page writes per update, each with a nonzero last page.
    # The next cold boot gets no expected bytes in its initramfs.

    def sample():
        token = secrets.token_hex(16).encode('ascii') + b'\n'
        data = secrets.token_bytes(3 * page + 31)
        files = {**archive, '/init': _SHELL + _WRITE_BODY, '/proof': token, '/testfile': data}
        return token, data, compare.carrier('persistent', files, work)

    def slow(rate, baseline, sample):
        token, data, medium = sample
        result, saved = _boot(work, loader, flat, medium, baseline, scenario=rate)
        _check(result, 0, _WRITER)
        epoch, body = persist_format.transition(baseline, saved)
        persist_rows.check(body, {b'/persist/token': token, b'/persist/data': data})
        print('Delayed commit:', rate, epoch, len(body), sha256(saved).hexdigest(), flush=True)
        return saved, len(body)

    prior = sample()
    token, data, _ = prior
    baseline, _ = slow('slow-5', persist_format.initial(), prior)
    update = sample()
    complete, length = slow('slow-2', baseline, update)
    if persist_format.read(baseline)[0] != 2 or persist_format.read(complete)[0] != 3:
        raise ValueError('unexpected bank selection')
    start = 2 * persist_format.BANK
    rounded = (length + page - 1) // page * page
    if rounded != 4 * page:
        raise ValueError('unexpected update size')
    readback = compare.carrier('persistent', {**archive, '/init': _SHELL + b'''
/usr/bin/cat /persist/token /persist/data
exit 7
'''}, work)
    if token in readback[1] or data in readback[1]:
        raise ValueError('recovery archive contains expected answer')
    for cut, amount in (('second-page', page), ('header', rounded)):
        result, partial = _boot(work, loader, flat, update[2], baseline, scenario=cut)
        _check(result, 126, _WRITER)
        # Require a real interrupted write, not a pre-I/O refusal. Timestamps
        # in the successful run and this run need not be identical.
        if (partial[:start] != baseline[:start] or partial[start+amount:] != baseline[start+amount:]
                or any(partial[i:i+page] == baseline[i:i+page] for i in range(start, start+amount, page))
                or persist_format.read(partial) != persist_format.read(baseline)):
            raise ValueError('failure did not preserve the last complete generation')
        if cut == 'header':
            persist_rows.check(partial[start:start+length],
                               {b'/persist/token': update[0], b'/persist/data': update[1]})
            if any(partial[start+length:start+rounded]):
                raise ValueError('padding changed before header publication')
        result, final = _boot(work, loader, flat, readback, partial)
        _check(result, 7, token + data)
        if final != partial:
            raise ValueError('recovery altered the image')
        print('Recovered epoch 2 after injected EIO:', cut, flush=True)


def direct_service(work, loader, flat):
    """Recover a service's explicit sync on a fresh VM with no exit commit."""
    if __package__:
        from . import persist_service
    else:
        import persist_service

    original = compare.init_files(arch_userspace.files())
    answer = secrets.token_hex(16)
    token = (answer + '\n').encode('ascii')
    volume = persist_format.initial()
    for writing in (True, False):
        # Fresh root, fresh manager challenge, fresh controller and memory.
        # Only the first medium has the answer. The second boot knows only
        # the file name, not the file contents.
        challenge = secrets.token_hex(16)
        records = compare.system_tree(original, challenge)
        key = '/etc/form-control.sh'
        records[key] = persist_service.script(records[key], writing)
        if any(p == '/persist' or p.startswith('/persist/') for p in records):
            raise ValueError('conflicting volume mount point')
        if '/etc/persist-challenge' in records:
            raise ValueError('conflicting challenge path')
        if writing:
            records['/etc/persist-challenge'] = token
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            root = Path(tmp)
            tree = root_media.prepare_system(root, records).by_uuid()
            if (answer.encode('ascii') in tree.archive) != writing:
                raise ValueError('inconsistent root disk challenge')
            result, after = _boot(root, loader, flat, None, volume, tree=tree)
            out, err, log = result
            if log != _BANNER:
                raise ValueError('unexpected kernel log from resident disk boot')
            receipt = compare.live_service(out + err, challenge, fsid=tree.selector)
            persist_service.check(out + err, answer, writing)
            if not writing:
                _reject_companions(root, loader, flat, tree)
        if writing:
            epoch, body = persist_format.transition(volume, after)
        else:
            if volume != after:
                raise ValueError('reading a service file changed the volume')
            epoch, body = persist_format.read(after)
        persist_rows.check(body, {b'/persist/token': token})
        volume = after
        print('Direct service:', 'saved' if writing else 'recovered',
              'epoch', epoch, 'uptime centiseconds', receipt['after_cs'],
              'volume', sha256(volume).hexdigest(), flush=True)


class ColdControls(unittest.TestCase):
    """No emulator needed. Check the private drive wiring and logging oracle."""
    def test_namespaces(self):
        cmd = _command(designated=True)
        self.assertEqual([cmd[i+1] for i, word in enumerate(cmd) if word == '-drive'], [
            'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on',
            'file=persist.raw,format=raw,if=none,id=data,cache=writethrough'])
        self.assertEqual(cmd[-6:], [
            '-device', 'nvme,serial=FORMTCG-VOLUME-00001,id=ctrl,bus=pcie.0,addr=0x5',
            '-device', 'nvme-ns,drive=boot,bus=ctrl,nsid=1,bootindex=1',
            '-device', 'nvme-ns,drive=data,bus=ctrl,nsid=2'])
        other = _command(designated=False)
        self.assertEqual([other[i] for i in range(len(cmd)) if cmd[i] != other[i]],
                         [cmd[-5].replace('00001,', '00002,')])
        self.assertEqual(cmd[cmd.index('-accel')+1], 'tcg,thread=single')
        self.assertEqual(cmd[cmd.index('-nic')+1], 'none')
        self.assertIn('-nodefaults', cmd)
        self.assertIn('-no-user-config', cmd)
        with self.assertRaises(ValueError):
            _command(designated='yes')
        with patch.object(efi_guest, '_qemu', return_value=cmd):
            with self.assertRaises(ValueError):
                _command(designated=True)

    def test_fault_scope(self):
        target = 'file=persist.raw,format=raw,if=none,id=data,cache=writethrough'
        default = _command(designated=True)
        index = default.index(target)
        for rate in (2, 5):
            cmd = default.copy()
            _disturb(None, cmd, f'slow-{rate}')
            self.assertEqual(cmd, default[:index] + [target + f',iops_wr={rate}'] + default[index+1:])
        for cut, sector in (('header', 16), ('second-page', 16392)):
            with tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                cmd = default.copy()
                _disturb(d, cmd, cut)
                self.assertEqual(cmd[index], 'file=blkdebug:eio.conf:' + target[5:])
                self.assertEqual(cmd[:index] + cmd[index+1:], default[:index] + default[index+1:])
                self.assertEqual((d / 'eio.conf').read_text().splitlines(), [
                    '[inject-error]', 'event = "write_aio"', 'errno = "5"', f'sector = "{sector}"'])
                with self.assertRaises(FileExistsError):
                    _disturb(d, default.copy(), cut)
        for cmd, fault in ((default.copy(), 'slow-2,extra'), (_command(designated=False), 'header'),
                           (default + [target], 'header'), (default[:-2], 'second-page')):
            with self.assertRaises(ValueError):
                _disturb(None, cmd, fault)

    def test_fault_output(self):
        normal = _command(designated=True)
        fault = normal.copy()
        fault[fault.index(_DATA)] = _FAULT_DATA
        with patch.object(subprocess, 'run') as run:
            result = run.return_value
            result.stdout, result.returncode = b'', 1
            for cmd, message in ((normal, b''), (fault, _EIO)):
                result.stderr = message
                self.assertEqual(_completed(Path('.'), cmd), 1)
            for cmd, out, err in ((normal, b'', _EIO), (fault, b'', b''),
                                  (fault, b'', _EIO * 2), (fault, b'!', _EIO),
                                  (fault, b'', b'unexpected\n' + _EIO),
                                  (fault[:-1], b'', _EIO)):
                result.stdout, result.stderr = out, err
                with self.assertRaises(ValueError):
                    _completed(Path('.'), cmd)

    def test_require_memory_fixture(self):
        with patch.object(efi_guest, 'application', side_effect=AssertionError):
            for candidate in (Path('volume.raw'), 'data', None, bytes(512)):
                with self.assertRaisesRegex(ValueError, 'in-memory'):
                    _boot(None, None, None, None, candidate)

    def test_exit(self):
        clean = (7, b'data', b'', b'Form Kernel: x86_64\n\nForm Kernel: exit 0x7 \n')
        _check(clean, 7, b'data')
        for n, bad in enumerate((0, b'other', b'extra', clean[-1] + b'!')):
            with self.assertRaises(ValueError):
                _check(clean[:n] + (bad,) + clean[n+1:], 7, b'data')


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        loader, flat = compare._images(work, pkg)
        exercise(work, loader, flat)
        disturbances(work, loader, flat)
        direct_service(work, loader, flat)


if __name__ == '__main__':
    main()
