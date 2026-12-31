"""Networkless native x64 acceptance. Serial confirms preboot only.

QMP is a private child-process pipe. All key and pointer input and the display
belong to a disposable emulated machine, with no host console connection.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import subprocess as sp
import time

if __package__:
    from . import firmware_boot as fw, handoff, native_pixels, native_pcm
    from .efi_kernel import require
else:
    import firmware_boot as fw, handoff, native_pixels, native_pcm
    from efi_kernel import require


# Stage displayed only on the native overview. The storage tab still
# represents the immutable read-only firmware snapshot in these cases.
_AUDIO = {'audio': 30, 'no-card': 13, 'wrong-card': 24, 'wrong-codec': 25, 'refuse-audio': 0}
_EIO = {'read-header': 4, 'read-array': 6}
_WITH_CARD = ('audio', 'refuse-audio', 'wrong-card', 'wrong-codec')


class Monitor:
    def __init__(self, proc, directory):
        self.proc, self.d, self.buffer = proc, directory, b''
        self.limit = time.monotonic() + 75
        require('QMP' in self.message(), 'missing QMP')
        self.cmd('qmp_capabilities')

    def message(self):
        while b'\n' not in self.buffer:
            left = self.limit - time.monotonic()
            require(0 < left and len(self.buffer) < 65536 and select.select([self.proc.stdout], [], [], left)[0], 'monitor timeout')
            data = os.read(self.proc.stdout.fileno(), 4096)
            require(data, 'monitor closed')
            self.buffer += data
        line, self.buffer = self.buffer.split(b'\n', 1)
        return json.loads(line)

    def cmd(self, op, **args):
        self.proc.stdin.write(json.dumps({'execute': op, 'arguments': args}).encode() + b'\n')
        self.proc.stdin.flush()
        while True:
            r = self.message()
            require('error' not in r, repr(r))
            if 'return' in r:
                return r['return']

    def key(self, k):
        self.cmd('send-key', keys=[dict(type='qcode', data=k)], **{'hold-time': 35})

    def mouse(self, dx=0, dy=0, *, left=None):
        events = [dict(type='rel', data=dict(axis=axis, value=delta))
                  for axis, delta in (('x', dx), ('y', dy)) if delta]
        if left is not None:
            events.append(dict(type='btn', data=dict(button='left', down=left)))
        self.cmd('input-send-event', events=events)

    def tape(self):
        p = self.d / 'boot.txt'
        if self.proc.poll() is not None:
            raise ValueError('terminated UEFI guest')
        if not p.is_file():
            return b''
        require(p.stat().st_size <= 65536, 'excessive serial log')
        return p.read_bytes()

    def wait(self, value, *, timeout=16):
        end = min(self.limit, time.monotonic() + timeout)
        while value not in self.tape():
            if time.monotonic() >= end:
                raise ValueError(f'missing boot message: {value!r}')
            time.sleep(.02)

    def screen(self):
        p = self.d / 'frame.ppm'
        require(not p.exists(), 'frame collision')
        self.cmd('screendump', filename='frame.ppm')
        require(0 < p.stat().st_size <= 8 << 20, 'display extent')
        raw = p.read_bytes()
        p.unlink()
        kind, geo, mask, pixels = raw.split(b'\n', 3)
        w, h = map(int, geo.split())
        require(kind == b'P6' and mask == b'255' and len(pixels) == 3*w*h and
                w >= 640 and h >= 400, 'PPM geometry')
        x, y = (w-640)//2, (h-400)//2
        self.geometry = w, h
        return b''.join(pixels[i:i+1920] for i in (3*(w*j+x) for j in range(y,y+400)))


def exercise(d, image, cores, block, fault, action):
    require(sha256(image).hexdigest() == handoff.IMAGE, 'unapproved image')
    require(cores in (1, 4) and block in (0, 512, 4096), 'unexpected hardware profile')
    d.mkdir()
    (d / 'Probe.efi').write_bytes(image)
    fw.media(d, image)
    fat = d / 'probe.fat'
    before = sha256(fat.read_bytes()).digest()
    split = action == 'high'
    machine = 'q35,max-ram-below-4g=512M' if split else 'q35'
    if action == 'no-8042':
        machine = 'q35,i8042=off'
    cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
           '-machine', machine, '-accel', 'tcg,thread=multi', '-cpu', 'max,tcg-cpuid=off',
           '-m', '1024' if split else '512', '-smp', str(cores), '-bios', fw.OVMF, '-display', 'none', '-nic', 'none',
           '-serial', 'file:boot.txt', '-qmp', 'stdio', '-device', 'VGA',
           '-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on',
           '-device', 'virtio-blk-pci,drive=probe,bootindex=1']
    if action == 'no-8042':
        cmd.extend(['-device', 'qemu-xhci,id=usb', '-device', 'usb-kbd,bus=usb.0',
                    '-device', 'usb-mouse,bus=usb.0'])
    if action == 'iommu':
        cmd.extend(['-device', 'intel-iommu'])
    if action in _WITH_CARD:
        # A file-only stereo backend: do not open an input or playback device.
        card = 'ich9-intel-hda' if action == 'wrong-card' else 'intel-hda'
        address = int(action == 'wrong-codec')
        cmd.extend(['-audiodev', 'wav,id=pcm,path=output.wav,out.frequency=48000,'
                    'out.channels=2,out.format=s16,timer-period=2000',
                    '-device', f'{card},id=audio',
                    '-device', f'hda-output,bus=audio.0,audiodev=pcm,cad={address}'])
    media = {}
    if block:
        contents = fw.disk(block, fault)
        for i in range(2 if action == 'duplicate' else 1):
            # Root-complex integrated endpoint is intentionally unsupported.
            # Test it separately from the downstream type 0 PCIe endpoint.
            unit = ('unit', 'spare')[i]
            path = d / (unit + '.raw')
            path.write_bytes(contents)
            media[path] = contents
            bus = ''
            if action in _EIO or action in ('direct', 'high', 'iommu', 'duplicate', 'refuse-direct'):
                port = f'storage{i}'
                cmd.extend(['-device', f'pcie-root-port,id={port},chassis={1+i},slot={5+i}'])
                bus = f'bus={port},'
            node = ',node-name=test-media' if action in _EIO else ''
            cmd.extend(['-drive', f'file={path.name},format=raw,if=none,id={unit},readonly=on{node}',
                        '-device', f'nvme,{bus}serial=form-{unit},drive={unit},logical_block_size={block},'
                        f'physical_block_size={block}'])
    env = {'HOME': str(d), 'TMPDIR': str(d), 'LC_ALL': 'C', 'PATH': '/usr/bin:/bin'}
    with (d / 'qemu.log').open('xb') as err, sp.Popen(cmd, cwd=d, env=env, stdin=sp.PIPE, stdout=sp.PIPE, stderr=err) as proc:
        try:
            m = Monitor(proc, d)
            m.wait(handoff.MESSAGES[8])
            report = interact(m, cores, block, fault, action)
            tape = m.tape()
            if action in _WITH_CARD:
                m.cmd('quit')
                require(proc.wait(4) == 0, 'unclean audio exit')
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(3)
            except sp.TimeoutExpired:
                proc.kill()
                proc.wait()
    require(sha256(fat.read_bytes()).digest() == before and
            all(p.read_bytes() == data for p, data in media.items()), 'altered media')
    if action in _WITH_CARD:
        path = d / 'output.wav'
        require(path.stat().st_size <= 44 + 192000 * 30, 'oversized WAV')
        data = path.read_bytes()
        if action == 'audio':
            report['pcm'] = native_pcm.inspect(data, capture=True)
        else:
            require(native_pcm.quiet(data), 'unexpected samples on refusal')
        report['capture_sha256'] = sha256(data).hexdigest()
    report['serial'] = sha256(tape).hexdigest()
    return report


def read_fault(m, stage, block):
    """Fail precisely one read on the synthetic device after EFI reads finish."""
    require(stage in (4, 6) and block in (512, 4096), 'unexpected failure target')
    # blkdebug addresses 512-byte sectors. Target the header, or the
    # third 4 KiB page of the primary array. The file remains read-only.
    offset = block if stage == 4 else 2 * block + 8192
    m.cmd('blockdev-add', **{
        'node-name': 'read-error', 'driver': 'blkdebug', 'read-only': True,
        'image': {'driver': 'file', 'filename': 'unit.raw', 'read-only': True},
        'inject-error': [dict(event='none', iotype='read', sector=offset // 512,
                              once=True, errno=5)]})
    m.cmd('blockdev-reopen', options=[{
        'node-name': 'test-media', 'driver': 'raw', 'read-only': True, 'file': 'read-error'}])


def block_stats(m, units, fault, *, failed_read=False):
    """Counters for the emulated device, not its host backing file."""
    def count(counters, key):
        value = counters.get(key)
        require(type(value) is int and value >= 0, f'invalid counter: {key}')
        return value

    values = {}
    for item in m.cmd('query-blockstats'):
        name = item.get('device')
        counters = item.get('stats')
        require(isinstance(name, str) and name in units and name not in values and
                isinstance(counters, dict), 'unexpected drive counters')
        for op in ('wr', 'unmap', 'zone_append'):
            for key in (f'{op}_bytes', f'{op}_operations', f'invalid_{op}_operations'):
                require(count(counters, key) == 0, f'unexpected block activity: {key}')
        for key in ('failed_unmap_operations', 'failed_zone_append_operations',
                    'invalid_rd_operations'):
            require(count(counters, key) == 0, f'unexpected block failure: {key}')
        # The test OVMF attempts a GPT repair during enumeration if only
        # the primary is corrupt. The read-only backend must reject it.
        # Pin that pre-confirmation observation and permit NO delta.
        failed = int(name == 'unit' and fault in ('header', 'entries'))
        require(count(counters, 'failed_wr_operations') == failed, 'unexpected failed writes')
        failed = int(name == 'unit' and failed_read)
        require(count(counters, 'failed_rd_operations') == failed, 'unexpected failed reads')
        values[name] = count(counters, 'rd_operations'), count(counters, 'rd_bytes')
    require(set(values) == set(units), 'unexpected drive inventory')
    return values


def check_delta(before, after, stage, block):
    require(before.keys() == after.keys(), 'drive inventory changed across handoff')
    require(stage in (0, 4, 5, 6, 7, 8, 11, 13, 15), 'unexpected read stage')
    if stage in (4, 5, 6, 7, 8):
        require(block in (512, 4096) and 'unit' in before, 'missing direct NVMe unit')
    for unit, start in before.items():
        reads, size = (0, 0)
        if unit == 'unit' and stage in (5, 6, 7, 8):
            pages = {5: 0, 6: 2, 7: 4, 8: 4}[stage]
            reads, size = 1 + pages, block + pages * 4096
        end = after[unit]
        require(end == (start[0]+reads, start[1]+size),
                f'{unit}: reads across handoff {start} -> {end}, expected +{reads}, +{size}')
    return after.get('unit', (0, 0))[1] - before.get('unit', (0, 0))[1]


def pointer_walk(m, expect):
    """A real emulated PS/2 mouse after handoff. Check every full redraw."""
    active = [dev for dev in m.cmd('query-mice') if dev['current']]
    require(len(active) == 1 and not active[0]['absolute'] and
            active[0]['name'] == 'QEMU PS/2 Mouse', 'expected the Q35 relative mouse')

    def click(x, y, **screen):
        for down in (True, False):
            m.mouse(left=down)
            expect(None, 'live', cursor=(x, y, down), **screen)

    # A positive delta of 16 includes the scan-code byte for Q. AUX bytes
    # must never halt the guest, change a tab by themselves or type text.
    m.mouse(16, -4)
    expect(None, 'live', cursor=(336, 196, 0))
    m.mouse(-16, -116)
    expect(None, 'live', cursor=(320, 80, 0))
    click(320, 80, tab=1)
    m.mouse(110, 110)
    expect(None, 'live', tab=1, cursor=(430, 190, 0))
    m.mouse(0, 120)
    expect(None, 'live', tab=1, cursor=(430, 310, 0))
    m.mouse(left=True)
    expect(None, 'live', tab=1, slot=128, cursor=(430, 310, 1))
    # Drag PREV across NEXT: no repeated action on held or released left.
    m.mouse(112, 0)
    expect(None, 'live', tab=1, slot=128, cursor=(542, 310, 1))
    m.mouse(left=False)
    expect(None, 'live', tab=1, slot=128, cursor=(542, 310, 0))
    click(542, 310, tab=1, slot=1)
    expect('right', 'live', tab=1, slot=2, cursor=(542, 310, 0))
    m.mouse(-124, -120)
    expect(None, 'live', tab=1, slot=2, cursor=(418, 190, 0))
    m.mouse(0, -110)
    expect(None, 'live', tab=1, slot=2, cursor=(418, 80, 0))
    click(418, 80, tab=1, slot=2)  # The gutter between STORAGE and NOTES.
    m.mouse(32, 0)
    expect(None, 'live', tab=1, slot=2, cursor=(450, 80, 0))
    click(450, 80, tab=2)
    expect('f', 'live', tab=2, note='F', cursor=(450, 80, 0))
    expect('r', 'live', tab=2, note='FR', cursor=(450, 80, 0))
    m.mouse(-404, 76)
    expect(None, 'live', tab=2, note='FR', cursor=(46, 156, 0))
    click(46, 156, tab=2, note='FR', pos=1)
    expect('o', 'live', tab=2, note='FOR', pos=2, cursor=(46, 156, 0))
    m.mouse(100, 80)
    expect(None, 'live', tab=2, note='FOR', pos=2, cursor=(146, 236, 0))
    click(146, 236, tab=2, note='FOR')  # A blank row clamps to the length.
    expect('m', 'live', tab=2, note='FORM', cursor=(146, 236, 0))
    m.mouse(-250, -250)
    expect(None, 'live', tab=2, note='FORM', cursor=(0, 0, 0))
    # Keep each burst below the QEMU PS/2 queue depth. An unbroken
    # 700-count input can leave the last delta queued until another event.
    m.mouse(350, 250)
    expect(None, 'live', tab=2, note='FORM', cursor=(350, 250, 0))
    m.mouse(350, 250)
    expect(None, 'live', tab=2, note='FORM', cursor=(639, 399, 0))
    expect('esc', 'live', cursor=(639, 399, 0))
    expect('q', 'halt')


def interact(m, cores, block, fault, action):
    legacy = action != 'no-8042'
    stage = 0 if not block else {'none': 8, 'header': 5, 'entries': 7}[fault]
    lines = ['Form Native / UEFI x64', 'RAM only | no disk writes | no boot-variable writes',
             f'CPUs online: {cores}', f'Workers rendered: {cores}', f'FADT advertises 8042: {int(legacy)}',
             f'NVMe read stage: {stage}']
    if block:
        lines.extend([f'Block size: {block}', f'Namespace blocks: {(16 << 20)//block}'])
    if stage == 8:
        lines.append('GPT entries in use: 2')
    lines.append('[P]review [N]ative [D]isk [A]udio [Q]uit. Timeout cancels.')
    receipt = ('\r\n'.join(lines) + '\r\n').encode()
    m.wait(receipt)
    require(m.tape().count(receipt) == 1, 'ambiguous firmware results')
    preboot = stage
    visible_block = block
    transferred = 0
    operations = 0
    direct = action in _EIO or action in ('direct', 'high', 'iommu', 'duplicate', 'integrated', 'refuse-direct')
    audio = _AUDIO.get(action)
    frames = []
    free = 0

    def expect(key, mode, *, tab=0, slot=1, note='', pos=None, cursor=(320, 200, 0)):
        nonlocal free
        if key:
            m.key(key)
        until = min(m.limit, time.monotonic() + 7)
        # Observe the display, not an arbitrary boot delay. Ignore incomplete
        # frames during the copy. Decode conventional KiB once, then require
        # the same count on all returns to the overview.
        want = None
        while time.monotonic() < until:
            time.sleep(0.045)
            frame = m.screen()
            if mode in ('live', 'static') and not free:
                try:
                    free = native_pixels.free_value(frame, split=action == 'high')
                except ValueError:
                    continue
            if want is None:
                want = native_pixels.render(m.geometry, cores, visible_block, stage, mode, tab=tab,
                                            slot=slot, note=note, pos=pos, free=free, direct=direct,
                                            audio=audio, legacy=legacy, cursor=cursor)
            if frame == want:
                frames.append(sha256(frame).hexdigest())
                return
            if mode in ('live', 'static') and len(frames) == 2:
                # The first map total may itself have been mid-copy.
                free = 0
                want = None
        raise ValueError(f'no matching {mode} frame at step {len(frames)}')

    require(direct or audio is not None or action in ('cancel', 'refuse', 'boot', 'pointer', 'no-8042'),
            'unknown handoff scenario')
    if action != 'cancel':
        expect('p', 'preview')
        expect('a' if audio is not None else ('d' if direct else 'n'), 'challenge')
        m.wait(b'Enter to leave UEFI. No return until power off. Q cancels.\r\n')
    if action in ('cancel', 'refuse', 'refuse-direct', 'refuse-audio'):
        m.key('q' if action == 'cancel' else 'x')
        m.wait(b'Return to firmware\r\n')
        # Wait for the start record. The earlier loading record contains
        # the same menu name and may be in a different serial read.
        end = min(m.limit, time.monotonic() + 16)
        while not fw.MENU.search(m.tape()):
            require(time.monotonic() < end, 'missing boot manager start')
            time.sleep(.02)
        require(fw.MENU.search(m.tape()) and
                m.tape().count(b'Enter to leave UEFI.') == int(action != 'cancel'),
                'did not return to firmware')
    else:
        units = ['probe']
        if block:
            units.append('unit')
        if action == 'duplicate':
            units.append('spare')
        if direct:
            if not block or action == 'duplicate':
                stage, visible_block = 13, 0
            elif action == 'iommu':
                stage, visible_block = 11, 0
            elif action == 'integrated':
                stage, visible_block = 15, 0
        # Snapshot after firmware readback, before the confirmation key.
        # Ordinary boots and all admission failures must issue no reads.
        before = block_stats(m, units, fault)
        if action in _EIO:
            require(preboot == 8 and fault == 'none', 'missing valid EFI disk')
            stage = _EIO[action]
            read_fault(m, stage, block)
            require(block_stats(m, units, fault) == before, 'changed initial read counters')
        if action == 'pointer':
            require(stage == 8, 'missing checked primary GPT for pointer test')
            expect('ret', 'live')
            pointer_walk(m, expect)
        elif legacy:
            expect('ret', 'live')
            expect('2', 'live', tab=1)
            if stage == 8:
                expect('right', 'live', tab=1, slot=2)
                expect('left', 'live', tab=1, slot=1)
                expect('left', 'live', tab=1, slot=128)
                expect('left', 'live', tab=1, slot=127)
            expect('3', 'live', tab=2)
            expect('f', 'live', tab=2, note='F')
            expect('r', 'live', tab=2, note='FR')
            expect('left', 'live', tab=2, note='FR', pos=1)
            expect('o', 'live', tab=2, note='FOR', pos=2)
            expect('right', 'live', tab=2, note='FOR')
            expect('m', 'live', tab=2, note='FORM')
            expect('q', 'live', tab=2, note='FORMQ')
            expect('backspace', 'live', tab=2, note='FORM')
            expect('esc', 'live')
            expect('3', 'live', tab=2, note='FORM')
            expect('esc', 'live')
            expect('q', 'halt')
        else:
            # EFI used a virtual USB keyboard; the native image has no
            # legacy controller to poll. Even a USB click on the storage
            # tab must leave the static notice alone.
            expect('ret', 'static')
            m.mouse(0, -120, left=True)
            expect(None, 'static')
            m.mouse(left=False)
            expect(None, 'static')
        after = block_stats(m, units, fault, failed_read=action in _EIO)
        transferred = check_delta(before, after, stage if direct else 0, block)
        operations = sum(after[n][0] - before[n][0] for n in units)
        require(not fw.MENU.search(m.tape()) and b'Return to firmware' not in m.tape(),
                'firmware return after consent')
    return dict(action=action, cpus=cores, block=block, fault=fault, read_stage=stage,
                firmware_stage=preboot, audio_stage=audio, handoff_read_bytes=transferred,
                handoff_read_operations=operations, failed_reads=int(action in _EIO),
                advertised_8042=legacy, conventional_kib=free,
                frames=frames, pixels_checked=len(frames)*640*400)


def check(directory):
    path = directory / 'boot.efi'
    image = path.read_bytes()
    firmware = Path(fw.OVMF).read_bytes()
    cases = ((1, 0, 'none', 'cancel'), (1, 512, 'none', 'refuse'),
             (4, 512, 'none', 'boot'), (1, 4096, 'none', 'boot'),
             (1, 0, 'none', 'boot'), (1, 512, 'header', 'boot'), (1, 4096, 'entries', 'boot'),
             (1, 512, 'none', 'refuse-direct'), (4, 512, 'none', 'direct'),
             (1, 4096, 'none', 'direct'), (1, 0, 'none', 'direct'),
             (1, 512, 'header', 'direct'), (1, 4096, 'entries', 'direct'),
             (1, 512, 'none', 'integrated'), (1, 512, 'none', 'duplicate'),
             (1, 0, 'none', 'refuse-audio'), (4, 512, 'none', 'audio'),
             (1, 0, 'none', 'no-card'), (1, 0, 'none', 'wrong-card'),
             (1, 0, 'none', 'wrong-codec'),
             (1, 512, 'none', 'read-header'), (1, 4096, 'none', 'read-array'),
             (1, 512, 'none', 'high'), (1, 512, 'none', 'iommu'),
             (1, 0, 'none', 'no-8042'), (1, 512, 'none', 'pointer'))
    tests = [exercise(directory / f'native-{i}', image, *args) for i, args in enumerate(cases)]
    require(path.read_bytes() == image and Path(fw.OVMF).read_bytes() == firmware,
            'changed native PE or firmware')
    return dict(image_sha256=handoff.IMAGE, ovmf_sha256=sha256(firmware).hexdigest(),
                environment='OVMF/TCG without the TCG CPUID label; not a physical qualification', tests=tests)
