"""Local mutation checks. No guest or privileged loader bytes executed here."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
from struct import pack
import subprocess
import tempfile
import unittest

if __package__:
    from . import console_io, efi_guest, efi_kernel as efi, guest_build, linux_control
else:
    import console_io
    import efi_guest
    import efi_kernel as efi
    import guest_build
    import linux_control


def closure(d, name):
    # Only for a negative test. Reach the independent flow checker rather
    # than letting the source-closure digest reject a changed procedure.
    h = sha256()
    queue = [name]
    seen = set()
    for key in queue:
        if key in seen:
            continue
        seen.add(key)
        data = (d / (key + '.form')).read_bytes()
        h.update(key.encode() + b'\0' + data + b'\0')
        queue.extend(re.findall(r'^import (\w+)$', data.decode(), re.M))
    return h.hexdigest()


class Loader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.root = guest_build.snapshot(cls.work)
        cls.k = cls.root / 'scripts/kernel'
        cls.loader = efi.loader(cls.root, cls.work)

    def test_smp_vectors(self):
        # Execute the identical unprivileged, memory-only bytes in a fresh
        # process. Never run the EFI adapter or change page tables here.
        cases = (('EfiRoster', 'roster', 'testRoster', 1808,
                  'd3a6279cdcdc40132ff8b6099fb1dbc6319a5f94bf8eabb85a7178a8fbeaf64a'),
                 ('EfiPark', 'park_tables', 'testParkTables', 1474,
                  'd219ed10e28df49a49b65de4fa4a4c8e53a3db659bf58444e951750d333d8956'),
                 ('EfiTables', 'ap_tables', 'testApTables', 1775,
                  '0b14278b538a0539e70a173399ef74212afa767f1ab47d201406ba89beaf810b'))
        for module, include, entry, size, digest in cases:
            with self.subTest(module=module), tempfile.TemporaryDirectory(dir=self.work) as tmp:
                d = Path(tmp)
                xps = Path(__file__).resolve().parent
                guest_build.run(d, 'clang', '-target', 'x86_64-linux-gnu', '-O2', '-Wall', '-Wextra',
                                '-Werror', '-fno-pie', '-nostdlib', '-ffreestanding', '-fno-stack-protector',
                                '-fno-builtin', '-mno-sse', '-mno-mmx', '-mno-red-zone', '-I', xps,
                                '-x', 'c', '-c', '-', '-o', 'vectors.o', data=f'''
#include "guest_vectors.h"
#include "{include}.inc"
__attribute__((force_align_arg_pointer, noreturn)) void runVectors(void) {{
    int v = {entry}();
    finish(row("FW SMP=", v) || v);
}}
'''.encode('ascii'))
                guest_build.run(d, 'clang', '-target', 'x86_64-linux-gnu', '-c',
                                self.work / 'checked' / (module + '.s'), '-o', 'unit.o')
                guest_build.run(d, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-e', 'runVectors',
                                '-o', 'vectors.elf', 'unit.o', 'vectors.o')
                rx = (d / 'vectors.elf').read_bytes()[4096:4096+size]
                self.assertEqual(efi.digest(rx), digest)
                self.assertEqual(self.loader[0].count(rx), 1)
                self.assertEqual(guest_build.run(d, './vectors.elf'),
                                 b'FW SMP=0000000000000000\nFORM CONTROL DONE\n')

    def test_memory_envelope(self):
        self.reject_flows((
            ('EfiLoad', 'efiLoad', 'if len > 0x1ffff000', 'if len > 0x20000000'),
            ('EfiStation', 'efiCarrier', 'if n > 0x4000000', 'if n > 0x4001000'),
            ('RootDigest', 'rootMatch', 'if n > 0x1ffff000', 'if n > 0x20000000'),
            ('EfiLoad', 'efiStage', 'endp = base + 0x40000000', 'endp = base + 0xc000000'),
            ('EfiLoad', 'efiLoad', 'free base EfiPageCount', 'free base 49152'),
            ('EfiMap', 'efiInventory', 'buffer + 0x4f000', 'buffer + 0x11000'),
            ('EfiSweep', 'smPrepare', 'start + 0x1ffff000', 'start + 0x20000000'),
            ('EfiSweep', 'smSweep', 'endp = base + 0x40000000', 'endp = base + 0xc000000'),
        ))
        self.coordinated('EfiStation', 'EfiStationPlan', (
            ('efiCarrierChecked', ('if n > 0x4000000', 'if n > 0x8000000'),
             ('external := lt (lit 0x4000000)', 'external := lt (lit 0x8000000)')),
        ))
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiWindowAdmission', ('EfiPageCount 262144', 'EfiPageCount 262143'),
             ('let pages := lit 0x40000;', 'let pages := lit 0x3ffff;')),
        ))

    def test_smp_flows(self):
        self.reject_flows((
            ('EfiLoad', 'efiEnd', 'status = call smLaunch base', 'status = call smLaunch work'),
            ('EfiLoad', 'efiEnd', 'status != 1 goto stop\nadmit:', 'status == 1 goto stop\nadmit:'),
            ('EfiCores', 'efiScan', 'smOwner buffer bytes stride vector', 'smOwner buffer bytes stride base'),
            ('EfiCores', 'efiScan', 'smCollect system buffer bytes stride base', 'smCollect system buffer bytes stride header'),
            ('EfiCores', 'efiScan', 'smPrepare base header vector', 'smPrepare base header bytes'),
            ('EfiCores', 'efiExit', 'alloc 1 2 1 slot', 'alloc 1 2 2 slot'),
            ('EfiCores', 'efiExit', 'free vector 1', 'free slot 1'),
            ('EfiCores', 'smCollect', 'cpu & 255', 'cpu & 15'),
            ('EfiCores', 'smOwner_scan', '0xfee00 < first', '0xfee01 < first'),
            ('EfiCores', 'smOwner_scan', 'if seen != 0', 'if seen == 0'),
            ('EfiSweep', 'smPrepare', 'first = first + 0xfffff', 'first = first + 0xffff'),
            ('EfiSweep', 'smWorker', 'if v != id goto bad', 'if v == id goto bad'),
            ('EfiSweep', 'smWorker', 'store64 slot n 16', 'store64 slot n 8'),
            ('EfiSweep', 'smWorker', 'call smSweep base first count index', 'call smSweep base first count 0'),
            ('EfiSweep', 'smPages_page', 'load64 p 4088', 'load64 p 4080'),
            ('EfiSweep', 'smSweep', 'step = count << 20', 'step = count << 19'),
            ('EfiSweep', 'smSweep_block', 'call efiQuiet ptr', 'call efiQuiet step'),
            ('EfiSweep', 'smAwait_poll', 'if value > expected goto bad', 'if value > expected goto ready'),
            ('EfiLaunch', 'smWave_send', 'smSend cpu id command', 'smSend cpu n command'),
            ('EfiLaunch', 'smStart', 'sipi | 0x4600', 'sipi | 0x4500'),
            ('EfiLaunch', 'smJoin_check', 'if id != v', 'if id == v'),
            ('EfiLaunch', 'smReset_clear', 'store64 slot 0 56', 'store64 slot 1 56'),
            ('EfiLaunch', 'smLaunch', 'row = ids + 4', 'row = ids + 0'),
            ('EfiLaunch', 'smLaunch', 'smJoin row first peers 2', 'smJoin row first peers 1'),
            ('EfiLaunch', 'smLaunch', 'smJoin ids slots count 3', 'smJoin ids slots count 2'),
        ))

    def test_smp_laws(self):
        self.coordinated('EfiCores', 'EfiCoresPlan', (
            ('smLease', ('free vector 1', 'free vector 0'),
             ('invoke free vector one z z z', 'invoke free vector z z z z')),
        ))
        self.coordinated('EfiSweep', 'EfiSweepPlan', (
            ('smStripe', ('ptr = ptr + step', 'ptr = ptr + n'),
             ('block (plus ptr step) step endp', 'block (plus ptr n) step endp')),
        ))
        self.coordinated('EfiLaunch', 'EfiLaunchPlan', (
            ('smIssue', ('smSend cpu id command', 'smSend cpu n command'),
             ('issue cpu id command', 'issue cpu n command')),
            ('smJoinIdentity', ('v = load64 slot 8', 'v = load64 slot 16'),
             ('read64 slot (lit 0x8) (fun (actual', 'read64 slot (lit 0x10) (fun (actual')),
        ))

    def test_native_flows(self):
        self.reject_flows((
            ('EfiLaunch', 'smLaunch', 'smParkTables base vector count v', 'smParkTables base vector id v'),
            ('EfiLaunch', 'smLaunch', 'smReady row 0x2f9000 peers', 'smReady row 0x2f9000 count'),
            ('EfiLaunch', 'smLaunch', 'store64 header v 64', 'store64 header v 56'),
            ('EfiLaunch', 'smReady_poll', 'v = call smAwait page 2', 'v = call smAwait page 1'),
            ('EfiLaunch', 'smReady_poll', 'v = load64 page 128', 'v = load64 page 120'),
            ('EfiLaunch', 'smReady_poll', 'page = page + 8192', 'page = page + 4096'),
            ('EfiTwin', 'smCount', 'p = load64 p 128', 'p = load64 p 120'),
            ('EfiTwin', 'smCount', 'n > 16', 'n > 17'),
            ('EfiTwin', 'smDoor', 'page < 0x2f9000', 'page < 0x2f8000'),
            ('EfiTwin', 'smDoor', 'x != 4096', 'x != 0'),
            ('EfiTwin', 'smDoor_wait', 'if x == 3 goto send', 'if x == 1 goto send'),
            ('EfiTwin', 'smDoor_wait', 'left = left -% 1', 'left = left -% 2'),
            ('EfiTwin', 'smDoor_wait', 'store64 page op', 'store64 page op 8'),
        ))

    def test_native_laws(self):
        self.coordinated('EfiLaunch', 'EfiLaunchPlan', (
            ('smWakeProof', ('v = load64 page 56', 'v = load64 page 48'),
             ('let tick := read64 page (lit 0x38) (fun', 'let tick := read64 page (lit 0x30) (fun')),
        ))
        self.coordinated('EfiTwin', 'EfiTwinPlan', (
            ('smNativeCount', ('n = load64 p 0x40c10', 'n = load64 p 0x40c18'),
             ('read64 p (lit 0x40c10) (fun', 'read64 p (lit 0x40c18) (fun')),
            ('smDoorBank', ('page >= 0x317000', 'page >= 0x319000'),
             ('lt page (lit 0x317000) aligned bad', 'lt page (lit 0x319000) aligned bad')),
            ('smDoorTransfer', ('if x != 2 goto bad', 'if x != 1 goto bad'),
             ('eq x two send bad', 'eq x one send bad')),
        ))

    def test_roster_flows(self):
        self.reject_flows((
            ('EfiRoster', 'smRoster', 'v = dst & 3', 'v = dst & 1'),
            ('EfiRoster', 'smRoster', 'v = dst + 4096', 'v = dst + 4092'),
            ('EfiRoster', 'smRoster', 'if v <= dst', 'if v < dst'),
            ('EfiRoster', 'smRoster', 'if v != len', 'if v == len'),
            ('EfiRoster', 'smRoster', 'if v != 1 goto bad', 'if v != 0 goto bad'),
            ('EfiRoster', 'smRoster', 'boot = 0', 'boot = 1'),
            ('EfiRoster', 'smRoster_scan', 'if left < size', 'if left <= size'),
            ('EfiRoster', 'smRoster_scan', 'if size != 16', 'if size != 12'),
            ('EfiRoster', 'smRoster_scan', 'if kind == 1 goto ioapic', 'if kind == 5 goto ioapic'),
            ('EfiRoster', 'smRoster_scan', 'uid = load32 ptr 12', 'uid = load32 ptr 8'),
            ('EfiRoster', 'smRoster_scan', 'if 254 < total', 'if 255 < total'),
            ('EfiRoster', 'smRoster_scan', 'row = dst + 64', 'row = dst + 60'),
            ('EfiRoster', 'smRoster_scan', 'if boot != 1', 'if boot == 1'),
            ('EfiRoster', 'smRoster_distinct', 'if v == aid', 'if v == uid'),
            ('EfiRoster', 'smRoster_distinct', 'row = row + 8', 'row = row + 4'),
            ('EfiRoster', 'smRoster_distinct', 'if flags == 0', 'if flags != 0'),
            ('EfiRoster', 'smRoster_distinct', 'if aid == bsp', 'if uid == bsp'),
            ('EfiRoster', 'smRoster_distinct', 'store32 slot aid', 'store32 slot uid'),
        ))

    def test_roster_laws(self):
        self.coordinated('EfiRoster', 'EfiRosterPlan', (
            ('smAdmission', ('if 0x7ffffffff000 < dst', 'if 0x7ffffffff004 < dst'),
             ('lt (lit 0x7ffffffff000) dst bad', 'lt (lit 0x7ffffffff004) dst bad')),
            ('smAdmission', ('if v != 0xfee00000', 'if v != 0xfee01000'),
             ('match (lit 0x24) (lit 0xfee00000)', 'match (lit 0x24) (lit 0xfee01000)')),
            ('smRecord', ('if 254 < aid', 'if 255 < aid'),
             ('lt (lit 0xfe) aid bad', 'lt (lit 0xff) aid bad')),
            ('smRecord', ('if 1 < flags', 'if 3 < flags'),
             ('lt one flags bad', 'lt three flags bad')),
            ('smRecord', ('if kind != 10', 'if kind != 16'),
             ('eq k (lit 0xa) xlint bad', 'eq k (lit 0x10) xlint bad')),
            ('smRecord', ('store32 dst bsp', 'store32 dst n'),
             ('write32 dst z bsp', 'write32 dst z n')),
            ('smAppend', ('if v == uid', 'if v == aid'),
             ('eq u uid bad step', 'eq u aid bad step')),
            ('smAppend', ('if 15 < n', 'if 16 < n'),
             ('lt (lit 0xf) n bad', 'lt (lit 0x10) n bad')),
            ('smAppend', ('slot = n * 4', 'slot = n * 1'),
             ('mul n four', 'mul n one')),
        ))

    def test_park_table_flows(self):
        self.reject_flows((
            ('EfiPark', 'smParkTables', 'if 0x80000000 < base goto bad', 'if 0x80001000 < base goto bad'),
            ('EfiPark', 'smParkTables', 'if vector >= 0xa0000 goto bad', 'if vector > 0xa0000 goto bad'),
            ('EfiPark', 'smParkTables', 'if 16 < count goto bad', 'if 17 < count goto bad'),
            ('EfiPark', 'smParkTables', 'if mode != 2 goto bad', 'if mode != 3 goto bad'),
            ('EfiPark', 'smParkTables_bridge', 't = base + 0xb7000', 't = base + 0xb6000'),
            ('EfiPark', 'smParkTables_bridge', 'store64 root entry 4088', 'store64 root entry 0'),
            ('EfiPark', 'smParkTables_lane', 'if x >= count goto done', 'if x > count goto done'),
            ('EfiPark', 'smParkTables_lane', 'x = j << 12', 'x = j << 13'),
            ('EfiPark', 'smParkTables_wipe', 'store64 ptr 0', 'store64 ptr 1'),
            ('EfiPark', 'smParkTables_high', 'x = j * 0x6000', 'x = j * 0x5000'),
            ('EfiPark', 'smParkTables_high', 'store64 park entry 4088', 'store64 park entry 4080'),
            ('EfiPark', 'smParkTables_high', 'store64 pt entry 32', 'store64 pt entry 24'),
        ))

    def test_park_table_laws(self):
        self.coordinated('EfiPark', 'EfiParkPlan', (
            ('parkCodeBits', ('rx = 1 | rx', 'rx = 3 | rx'),
             ('def parkRx : W64 := 0x1', 'def parkRx : W64 := 0x3')),
            ('parkDataBits', ('rw = 0x8000000000000003', 'rw = 0x8000000000000007'),
             ('def parkRW : W64 := 0x8000000000000003', 'def parkRW : W64 := 0x8000000000000007')),
            ('parkApicBits', ('0x80000000fee0001b 48', '0x80000000fee00003 48'),
             ('def parkUC : W64 := 0x80000000fee0001b', 'def parkUC : W64 := 0x80000000fee00003')),
            ('parkAdmission', ('if count < 1 goto bad', 'if count < 2 goto bad'),
             ('let size := lt count (lit 0x1) fail', 'let size := lt count (lit 0x2) fail')),
            ('parkAdmission', ('if mode != 2 goto bad', 'if mode != 3 goto bad'),
             ('(eq mode (lit 0x2) start fail)', '(eq mode (lit 0x3) start fail)')),
            ('parkBridge', ('store64 root entry 4088', 'store64 root entry 4080'),
             ('let root := write64 (plus base (lit 0x50000)) (lit 0xff8)',
              'let root := write64 (plus base (lit 0x50000)) (lit 0xff0)')),
            ('parkLane', ('stop = park + 4096', 'stop = park + 4088'),
             ('j park park (plus park (lit 0x1000))', 'j park park (plus park (lit 0xff8))')),
            ('parkWipe', ('if ptr < stop goto wipe', 'if ptr <= stop goto wipe'),
             ('(lt next stop again map)\n\ndef Plan_smParkTables_high',
              '(lt stop next map again)\n\ndef Plan_smParkTables_high')),
            ('parkHigh', ('mail = 0x2f9000 + x', 'mail = 0x2fa000 + x'),
             ('let mail := plus (lit 0x2f9000) (shl j (lit 0xd));\n  let link',
              'let mail := plus (lit 0x2fa000) (shl j (lit 0xd));\n  let link')),
            ('parkHigh', ('if mode != 1 goto leaves', 'if mode != 2 goto leaves'),
             ('eq mode (lit 0x1) (write (lit 0x30)', 'eq mode (lit 0x2) (write (lit 0x30)')),
            ('parkHigh', ('store64 shadow entry 4088', 'store64 shadow entry'),
             ('let user := write64 shadow (lit 0xff8)', 'let user := write64 shadow z')),
            ('parkHigh', ('store64 pt entry 80', 'store64 pt entry 88'),
             ('let window := write (lit 0x50) (rw pt)', 'let window := write (lit 0x58) (rw pt)')),
        ))

    def test_ap_table_flows(self):
        self.reject_flows((
            ('EfiTables', 'smClear', 'ptr + 0x70000', 'ptr + 0x6f000'),
            ('EfiTables', 'smClear_wipe', 'store64 ptr 0', 'store64 ptr 1'),
            ('EfiTables', 'smSpan_next', 'if stop < offset goto edge', 'if stop <= offset goto edge'),
            ('EfiTables', 'smSpan_next', 'entry = 0x80 | entry', 'entry = 0x82 | entry'),
            ('EfiTables', 'smSpan_edge', 'offset = origin + 512', 'offset = origin + 511'),
            ('EfiTables', 'smSpan_put', 'entry = 0xfffff000 & page', 'entry = 0xffffe000 & page'),
            ('EfiTables', 'smTables', 'if text < top goto bad', 'if text < top goto valid'),
            ('EfiTables', 'smTables', 'call smSpan base text limit 1', 'call smSpan base text limit 3'),
            ('EfiTables', 'smTables', 'if 0x80000000 < base goto bad', 'if 0x80001000 < base goto bad'),
            ('EfiTables', 'smTables', 'if 0x20200000 < delta goto bad', 'if 0x20300000 < delta goto bad'),
        ))

    def test_ap_table_laws(self):
        self.coordinated('EfiTables', 'EfiTablesPlan', (
            ('smCodeBits',
             ('call smSpan base vector stop 1\ncall smSpan base text limit 1',
              'call smSpan base vector stop 3\ncall smSpan base text limit 3'),
             ('def smRx : W64 := 0x1', 'def smRx : W64 := 0x3')),
            ('smSchedule',
             ('call smSpan base start first 0x8000000000000001',
              'call smSpan base start first 0x8000000000000003'),
             ('first (lit smRo) heap', 'first (lit smRw) heap')),
            ('smTableAdmission',
             ('if 0x40000 < x goto bad', 'if 0x41000 < x goto bad'),
             ('let size := lt (lit 0x40000) (sat limit text) bad aligned;\n  let code',
              'let size := lt (lit 0x41000) (sat limit text) bad aligned;\n  let code')),
            ('smEdge', ('page = page + 4096', 'page = page + 8192'),
             ('(next base (plus page (lit 0x1000)) stop mode)',
              '(next base (plus page (lit 0x2000)) stop mode)')),
            ('smEdge', ('slot = 3\ngoto put', 'slot = 2\ngoto put'),
             ('(save (lit 0x3)) (save (lit 0x2));\n  let far := lt last b outer split',
              '(save (lit 0x2)) (save (lit 0x2));\n  let far := lt last b outer split')),
            ('smHugeArchiveBits', ('entry = 0x80 | entry', 'entry = 0x82 | entry'),
             ('bor (lit 0x80) (band (lit 0xffe00000)', 'bor (lit 0x82) (band (lit 0xffe00000)')),
            ('smProgress', ('offset = 0x1fffff & page', 'offset = 0xfffff & page'),
             ('let align := eq (band (lit 0x1fffff) page)', 'let align := eq (band (lit 0xfffff) page)')),
            ('smProgress', ('offset = page + 0x200000', 'offset = page + 0x400000'),
             ('let end := plus page (lit 0x200000);\n  let huge := write64 dst z (smHugeEntry V lit band bor page mode)',
              'let end := plus page (lit 0x400000);\n  let huge := write64 dst z (smHugeEntry V lit band bor page mode)')),
            ('smWipe', ('ptr = ptr + 8', 'ptr = ptr + 16'),
             ('let next := plus ptr (lit 0x8);\n  write64', 'let next := plus ptr (lit 0x10);\n  write64')),
        ))

    def test_native_sites(self):
        # Exercise the relocation and exact post-link quotation with the
        # two real providers. The surrounding test bytes are not a kernel.
        # No synthetic input can satisfy native()'s production preimage pin.
        io = console_io
        before = bytes(range(256)) * (efi.LOW_BYTES // 256)
        bodies = dict(Count=self.loader[0][-345:-249], Door=self.loader[0][-249:])
        pcs = dict(arena=0x1cc000, twinPage=0x2f9000, cpuCount=0x100acc,
                   kMemory=0x100b2e, twinDoor=0x1712a9, fdTransfer=0x1713c5)
        after = io._install(before, bodies)
        self.assertEqual(after, before[:0xacc] + bodies['Count'] + b'\x90'*2 +
                         before[0xb2e:0x712a9] + bodies['Door'] + b'\x90'*35 + before[0x713c5:])
        d = self.work / 'native-sites'
        d.mkdir()
        io._recheck(self.root, d, after)
        for name in ('Octets', 'EntryImage', 'GatePC', 'BootImage'):
            shutil.copy(self.k / 'machine' / (name + '.form'), d)
        for name in ('ConsoleIo', 'ConsoleTwin', 'ConsoleTwinCheck'):
            shutil.copy(Path(io.__file__).with_name(name + '.form'), d)

        def check(addresses, dst):
            (d / 'ConsoleTwinBytes.form').write_bytes(io._native_quote(addresses, bodies, before, dst))
            return guest_build.run(d, self.root / 'form', '--check', 'ConsoleTwinCheck.form')

        self.assertIn(b'checked cnCheckedFrame by term', check(pcs, after))
        for name, tag in (('arena', 'Arena'), ('twinPage', 'Bank'), ('cpuCount', 'CountPC'),
                          ('kMemory', 'CountEnd'), ('twinDoor', 'DoorPC'), ('fdTransfer', 'DoorEnd')):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'cnChecked' + tag):
                check({**pcs, name: pcs[name] + 1}, after)
        for pos, tag in ((0xacc, 'Count'), (0xb2d, 'Count'), (0x712a9, 'Door'), (0x713c4, 'Door')):
            changed = after[:pos] + bytes([after[pos] ^ 1]) + after[pos+1:]
            with self.subTest(pos=pos), self.assertRaisesRegex(RuntimeError, 'cnChecked' + tag):
                check(pcs, changed)

    def test_work(self):
        self.assertEqual(len(efi.MODULES), 72)
        parts = [(self.work / 'checked' / (module + '.s')).read_bytes() for module in efi.MODULES]
        report = (self.work / 'boot.work').read_bytes()
        efi._work('EfiProfile', parts, report)
        for old, new in [(b'ops=xQz', b'ops=xRz'), (b'CESpep', b'pESpep'),
                         (b'SwiiiASt', b'SriiiASt'),
                         (b'branch=16', b'branch=15'), (b'Vi3t', b'ViIt'), (b'i5tK', b'iUtK')]:
            with self.subTest(old=old):
                self.assertIn(old, report)
                with self.assertRaisesRegex(ValueError, 'wrong boot'):
                    efi._work('EfiProfile', parts, report.replace(old, new, 1))
        for stale in [parts[:1], parts[:-1], parts[::-1], [*parts[:-1], parts[-1] + b'\n']]:
            with self.assertRaisesRegex(ValueError, 'wrong boot'):
                efi._work('EfiProfile', stale, report)
        with self.assertRaisesRegex(ValueError, 'wrong boot'):
            efi._work('BootContract', parts, report)
        efi._work('EfiProfile', parts, report)

    def test_pe(self):
        # Decoy data for link tests only. Never put this on a guest drive.
        app = efi.application(self.work, self.loader, bytes(3 << 20), b'X' * 512)
        payload = (self.work / 'payload.bin').read_bytes()
        text, _ = self.loader
        self.assertEqual(payload, pack('<QQ', 512, 0x300058) + bytes(3 << 20) +
                         sha256(b'X' * 512).digest() + bytes(40))
        marker = b'\x28\xb5\x2f\xfd'
        for carrier, plain in ((marker, b''), (marker, None), (b'raw', b'plain')):
            with self.assertRaises(ValueError):
                efi.application(self.work, self.loader, bytes(3 << 20), carrier, expanded=plain)
        self.assertNotIn(b'X' * 512, app)
        for pos in (0, 128, 160, 212, 296, 384, 424, 460, 512, 1024, 1400,
                    efi.DATA_FILE, efi.DATA_FILE + 8, efi.DATA_FILE + 7 + len(payload), -512, -504, -1):
            with self.subTest(pos=pos):
                bad = bytearray(app)
                bad[pos] ^= 1
                with self.assertRaises(ValueError):
                    efi.check_pe(bad, text, payload)
        with self.assertRaises(ValueError):
            efi.check_pe(app, text, payload[:-1])
        with self.assertRaises(ValueError):
            efi.application(self.work, self.loader, bytes(3 << 20), b'')

        for size in (1 << 20, (2 << 20) - 1, 2 << 20, (2 << 20) + 1, (3 << 20) - 1, (3 << 20) + 1):
            with self.subTest(size=size), self.assertRaisesRegex(ValueError, 'payload length'):
                efi.application(self.work, self.loader, bytes(size), b'X')

    def test_compressed_receipt(self):
        expanded = linux_control.newc({'/init': b'fixture'})
        carrier = linux_control.zstd(self.work, expanded)
        flat = bytes(3 << 20)
        efi.application(self.work, self.loader, flat, carrier, expanded=expanded)
        self.assertEqual((self.work / 'payload.bin').read_bytes(),
                         pack('<QQ', len(carrier), 0x300058) + flat + sha256(carrier).digest() +
                         pack('<Q', len(expanded)) + sha256(expanded).digest())

    def test_low_window(self):
        # A tiny file-backed prefix with BSS extending right to the end of
        # the allocation is valid. One more byte must never be truncated.
        def flatten(end):
            data = pack('<3I', 0x1badb002, 3, 0xe4524ffb) + b'RW'
            ranges = ((0x100000, 0, 12, 12, 5), (0x101000, 12, 1, 1, 4),
                      (0x102000, 13, 1, end - 0x102000, 6))
            headers = b''.join(pack('<8I', 1, 180 + offset, base, base, length,
                                    size, flags, 4096)
                               for base, offset, length, size, flags in ranges)
            return efi._flat_image(bytes(84) + headers + data, (0x101000, 0x102000, end))

        flat = flatten(0x400000)
        self.assertEqual(len(flat), 3 << 20)
        self.assertEqual(flatten(0x300001), flat)
        self.assertEqual(flat[0x1000:0x2001:0x1000], b'RW')
        self.assertFalse(any(flat[0x2001:]))
        with self.assertRaisesRegex(ValueError, 'reserved window'):
            flatten(0x400001)

    def test_twin(self):
        elf = bytearray((self.work / 'boot.elf').read_bytes())
        # Alter the actual Multiboot destination without changing code size.
        pos = elf.index(bytes.fromhex('ba 0c 00 10 00 ff e2'), 4096, 4096 + efi.RAW_SIZE)
        elf[pos+1] ^= 4
        with self.assertRaisesRegex(ValueError, 'unreviewed EFI ABI'):
            efi._text(elf)
        # The machine check, not just PE equality, must catch bad lowering.
        elf[pos+1] ^= 4
        elf[4096+efi.RAW_SIZE] ^= 1
        (self.work / 'bad.elf').write_bytes(elf)
        with self.assertRaisesRegex(RuntimeError, 'machine'):
            guest_build.run(self.work, 'bash', 'q/machine/check.sh', self.root / 'form',
                            'linux', self.work / 'bad.elf', ','.join(efi.MODULES))

    def test_snapshot_stamp(self):
        cmd = ('bash', 'scripts/kernel/fip/form-os.sh', '--sources')
        expected = guest_build.run(guest_build.ROOT, *cmd)
        self.assertEqual(guest_build.run(self.root, *cmd), expected)
        for name in ('bootstrap/native.elf', 'scripts/kernel/fip/worker.py'):
            with self.subTest(source=name):
                path = self.root / name
                saved = path.read_bytes()
                try:
                    path.unlink()
                    with self.assertRaises(RuntimeError):
                        guest_build.run(self.root, *cmd)
                finally:
                    path.write_bytes(saved)
                self.assertEqual(guest_build.run(self.root, *cmd), expected)

    def test_missing_evidence(self):
        path = self.k / 'machine/QuoteSource.awk'
        saved = path.read_bytes()
        try:
            path.unlink()
            with self.assertRaisesRegex(ValueError, 'machine evidence'):
                efi._inputs(self.root)
        finally:
            path.write_bytes(saved)

    def test_row_geometry(self):
        # The proposed ordinal alone does not establish a row identity.
        self.reject_flows((
            ('DiskNode', 'dtReserve', 'row = count * 6144', 'row = count * 6145'),
            ('DiskNames', 'dtFind_scan', 'row = lo * 6144', 'row = lo * 8192'),
            ('DiskNames', 'dtRef_scan', 'row = seen * 6144', 'row = seen * 8192'),
            ('DiskNames', 'dtMatch_scan', 'row = row + 6144', 'row = row + 6143'),
            ('DiskOrder', 'dtoPath', 'top = row + 6144', 'top = row + 8192'),
            ('DiskOrder', 'dtoRender_loop', 'row = row + 6144', 'row = row + 6145'),
            ('DiskOrder', 'dtOrder', 'fence = h + 0x3030000', 'fence = h + 0x302ffff'),
            ('DiskOrder', 'dtOrder', 'limit = count * 6144', 'limit = count * 8192'),
            ('DiskOrder', 'dtOrder', 'scratch = h + 0x11000', 'scratch = h + 0x9000'),
            ('DiskPack', 'dtPack', 'if prior > 8192', 'if prior > 8193'),
            ('DiskPack', 'dtPack_loop', 'if delta >= 0x3000000', 'if delta > 0x3000000'),
            ('DiskPack', 'dtPack_loop', 'slot = delta / 6144', 'slot = delta / 6143'),
            ('DiskPack', 'dtPack_loop', 'if flag != delta', 'if flag == delta'),
            ('DiskPack', 'dtPack_loop', 'seen = h + 0x21000', 'seen = h + 0x11000'),
            ('HomeView', 'dmClear', 'p = h + 0x21000', 'p = h + 0x11000'),
        ))
        self.coordinated('DiskPack', 'DiskPackPlan', (
            ('dtSlotChecked', ('flag = slot * 6144', 'flag = slot * 6145'),
             ('eq (mul slot (lit dlStep)) delta', 'eq (mul slot (lit 0x1801)) delta')),
            ('dtSlotChecked', ('if delta >= 0x3000000', 'if delta >= 0x3000001'),
             ('lt delta (lit dlRowBytes)', 'lt delta (lit 0x3000001)')),
        ))
        self.coordinated('HomeView', 'HomeViewPlan', (
            ('dmStoreCount', ('left = 1024', 'left = 512'),
             ('dmStores : W64 := 0x400', 'dmStores : W64 := 0x200')),
        ))
        self.coordinated('DiskTree', 'DiskLayout', (
            ('diskLayoutChecked', None, ('dlStep : W64 := 0x1800', 'dlStep : W64 := 0x17ff')),
            ('diskLayoutChecked', None, ('dlFence : W64 := 0x3030000', 'dlFence : W64 := 0x302ffff')),
            ('diskLayoutChecked', None, ('dlTmp : W64 := 0x11000', 'dlTmp : W64 := 0x10ff8')),
            ('diskLayoutChecked', None, ('dlBitmap : W64 := 0x21000', 'dlBitmap : W64 := 0x20ff8')),
        ))

    def test_owner_fields(self):
        writes = 'store64 p field 22\nfield = load32 owner 116\nfield = call dtHex field\nstore64 p field 30'
        self.reject_flows([
            ('DiskNode', 'dtNode', 'ids & 0xffffffff\nif x == 0xffffffff', 'ids & 0xffffffff\nif x == 0xfffffffe'),
            ('DiskNode', 'dtNode', 'ids >> 32\nif x == 0xffffffff', 'ids >> 32\nif x == 0xfffffffe'),
            ('DiskNode', 'dtNode', 'if ids != 0 goto bad', 'if ids != 1 goto bad'),
            ('DiskNode', 'dtNode', 'store64 row ids 112', 'store64 row ids 104'),
            ('DiskPack', 'dtRecord', 'owner = load64 row 88', 'owner = load64 row 96'),
            ('DiskPack', 'dtRecord', 'load32 owner 112', 'load32 owner 116'),
            ('DiskPack', 'dtRecord', 'load32 owner 116', 'load32 owner 112'),
            ('DiskPack', 'dtRecord', writes, 'store64 p field 30\nfield = load32 owner 116\nfield = call dtHex field\nstore64 p field 22'),
        ])
        self.coordinated('DiskNode', 'DiskNodePlan', (
            ('dtOwnerChecked', ('if ids != 0 goto bad', 'if ids != 1 goto bad'),
             ('let root := eq ids (lit 0x0)', 'let root := eq ids (lit 0x1)')),
        ))
        # The independent record law wraps the same expression in an extra parenthesis.
        check = ('eq v z bad (read64 row (lit 0x58) (fun (owner : V) =>\n'
                 '        eq owner z bad (read64 row (lit 0x50) (choose v owner))))));\n'
                 '    eq len z bad (lt (lit 0xffe) len bad check))\n')
        self.coordinated('DiskPack', 'DiskPackPlan', (
            ('dtRecordChecked', ('owner = load64 row 88', 'owner = load64 row 96'),
             (check, check.replace('0x58', '0x60'))),
        ))

    def test_link_target_flows(self):
        self.reject_flows([
            ('DiskNode', 'dtText_loop', 'if x < 127 goto ascii', 'if x < 128 goto ascii'),
            ('DiskNode', 'dtText_loop', 'if x < 194 goto bad', 'if x < 192 goto bad'),
            ('DiskNode', 'dtText_loop', 'if x < 240 goto check', 'if x < 241 goto check'),
            ('DiskNode', 'dtText_loop', 'if n < width goto bad', 'if n > width goto bad'),
            ('DiskNode', 'dtText_loop', 'dtUtf p width', 'dtUtf p n'),
            ('DiskNode', 'dtText_loop', 'dtUtf p width\nif x != 1', 'dtUtf p width\nif x == 1'),
            ('DiskNode', 'dtText_loop', 'p = p + width', 'p = p + 1'),
            ('DiskNode', 'dtText_loop', 'n = n - width', 'n = n - 1'),
        ])
        self.coordinated('DiskNode', 'DiskNodePlan', (
            ('dtSpanChecked', ('if n < width goto bad', 'if width < n goto bad'),
             ('lt n width fail (utf', 'lt width n fail (utf')),
            ('dtSpanChecked', ('dtUtf p width', 'dtUtf p n'),
             ('fail (utf p width (fun', 'fail (utf p n (fun')),
            ('dtSpanChecked', ('dtUtf p width\nif x != 1', 'dtUtf p width\nif x == 1'),
             ('eq ok one (move width) fail', 'eq ok one fail (move width)')),
            ('dtLeadChecked', ('width = 4\ncheck:', 'width = 3\ncheck:'),
             ('(check (lit 0x4))))))\n\ndef DtLeadExact', '(check (lit 0x3))))))\n\ndef DtLeadExact')),
        ))

    def test_link_layout_proofs(self):
        # Both inline conventions must use the inode's exact stored length.
        # The optional zero belongs to the extent, not the copied target.
        self.reject_flows([
            ('DiskNode', 'dtNode', 'if x == size goto reserve', 'if x != size goto reserve'),
            ('DiskNode', 'dtData', 'call dtLink row s off p n', 'call dtLink h s off p n'),
            ('DiskNode', 'dtLink', 'stored = load64 row 72', 'stored = load64 row 40'),
            ('DiskNode', 'dtLink', 'if n != expected goto bad', 'if n < expected goto bad'),
            ('DiskNode', 'dtLink', 'load64 p 8\nif x != stored', 'load64 p 8\nif x != size'),
            ('DiskNode', 'dtLink', 'if stored == size goto text', 'if stored != size goto text'),
            ('DiskNode', 'dtLink', 'x = load8 tail\nif x != 0', 'x = load8 tail\nif x == 0'),
            ('DiskNode', 'dtText_loop', 'if n == 0 goto done', 'if n == 1 goto done'),
        ])
        self.coordinated('DiskNode', 'DiskNodePlan', (
            ('dtStoredChecked', ('if stored == size goto header', 'if stored == x goto header'),
             ('eq bytes size accept (eq', 'eq bytes padded accept (eq')),
            ('dtTailChecked', ('tail = src + size', 'tail = src + stored'),
             ('decode (read8 (plus src size) z', 'decode (read8 (plus src stored) z')),
        ))

    def test_admission(self):
        # A new digest is not a proof of the changed semantics. Each test
        # reaches the specified independent procedure or cut obligation.
        cases = [
            ('EfiVideo', 'efiVideoRange', 'p & mask', 'p & 0'),
            ('EfiVideo', 'efiVideoRange', 'stop < p', 'stop < 1'),
            ('EfiVideo', 'efiVideoRange', 'base < stop', 'base < p'),
            ('EfiVideo', 'efiVideo', 'base > 0x80000000', 'base > 0x80001000'),
            ('EfiVideo', 'efiVideo', 'base & 4095', 'base & 2047'),
            ('EfiVideo', 'efiVideo', 'base boot 328 7', 'base boot 328 3'),
            ('EfiVideo', 'efiVideo', 'load64 boot 320', 'load64 boot 312'),
            ('EfiVideo', 'efiVideo', 'slot 0 0\nif x != 0', 'slot 0 0\nif x == 0'),
            ('EfiVideo', 'efiPanel', 'base mode 40 7', 'base mode 40 3'),
            ('EfiVideo', 'efiPanel', 'x >= len', 'x > len'),
            ('EfiVideo', 'efiPanel', 'len < 36', 'len < 35'),
            ('EfiVideo', 'efiPanel', 'base info len 3', 'base info len 1'),
            ('EfiVideo', 'efiVideoColor', 'f = load32 info 12', 'f = load32 info 16'),
            ('EfiVideo', 'efiVideoColor', 'if f == 1 goto bgr', 'if f == 1 goto rgb'),
            ('EfiVideo', 'efiVideoColor', 'if f == 0 goto rgb', 'if f == 0 goto bgr'),
            ('EfiVideo', 'efiVideoColor', 'if f != 2 goto bad', 'if f != 3 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'x = load32 info 20', 'x = load32 info 24'),
            ('EfiVideo', 'efiVideoColor', 'if x != 0xff00 goto bad', 'if x != 0xff01 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'x = load32 info 28', 'x = load32 info 20'),
            ('EfiVideo', 'efiVideoColor', 'if x != 0xff000000 goto bad', 'if x != 0xfe000000 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'r = load32 info 16', 'r = load32 info 24'),
            ('EfiVideo', 'efiVideoColor', 'b = load32 info 24', 'b = load32 info 16'),
            ('EfiVideo', 'efiVideoColor', 'if r == 0xff goto low', 'if r == 0xfe goto low'),
            ('EfiVideo', 'efiVideoColor', 'if r != 0xff0000 goto bad', 'if r != 0xff0001 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'if b != 0xff goto bad', 'if b != 0xfe goto bad'),
            ('EfiVideo', 'efiVideoColor', 'if b != 0xff0000 goto bad', 'if b != 0xff0001 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'return 0x0810080808000120', 'return 0x0800080808100120'),
            ('EfiVideo', 'efiPanel', 'bar = load64 mode 24', 'bar = load32 mode 24'),
            ('EfiVideo', 'efiPanel', 'if bar < 0x80000000 goto bad', 'if bar < 0x7ffff000 goto bad'),
            ('EfiVideo', 'efiPanel', 'if bar >= 0x10000000000 goto bad', 'if bar > 0x10000000000 goto bad'),
            ('EfiVideo', 'efiPanel', 'x = bar & 4095', 'x = bar & 2047'),
            ('EfiVideo', 'efiPanel', 'x = bar & 4095\nif x != 0 goto bad', 'x = bar & 4095\nif x == 0 goto bad'),
            ('EfiVideo', 'efiPanel', 'x = base + 0x40000000', 'x = base + 0x3ffff000'),
            ('EfiVideo', 'efiPanel', 'if bar < x goto bad', 'if bar <= x goto bad'),
            ('EfiVideo', 'efiPanel', 'size = load64 mode 32', 'size = load64 mode 24'),
            ('EfiVideo', 'efiPanel', 'if size > 0x4000000 goto bad', 'if size > 0x4000001 goto bad'),
            ('EfiVideo', 'efiPanel', 'x = load32 info\nif x != 0 goto bad', 'x = load32 info\nif x == 0 goto bad'),
            ('EfiVideo', 'efiPanel', 'color = call efiVideoColor info', 'color = call efiVideoColor mode'),
            ('EfiVideo', 'efiPanel', 'if color == 0 goto bad', 'if color != 0 goto bad'),
            ('EfiVideo', 'efiPanel', 'stride = load32 info 32', 'stride = load32 info 4'),
            ('EfiVideo', 'efiPanel', 'bytes = pitch * height', 'bytes = pitch * width'),
            ('EfiVideo', 'efiPanel', 'if x != 1 goto bad\nstop = bar + bytes', 'if x != 1 goto bad\nstop = bar + pitch'),
            ('EfiVideo', 'efiPanel', 'if bar >= 0x100000000 goto high', 'if bar > 0x100000000 goto high'),
            ('EfiVideo', 'efiPanel', 'if bar >= 0xc0000000 goto middle', 'if bar > 0xc0000000 goto middle'),
            ('EfiVideo', 'efiPanel', 'if stop > 0xc0000000 goto bad', 'if stop > 0xc0001000 goto bad'),
            ('EfiVideo', 'efiPanel', 'if stop > 0xe0000000 goto bad', 'if stop > 0xe0001000 goto bad'),
            ('EfiVideo', 'efiPanel', 'high:\nif stop > 0x10000000000 goto bad', 'high:\nif stop > 0x10000001000 goto bad'),
            ('EfiVideo', 'efiPanel', 'store64 base bar 88', 'store32 base bar 88'),
            ('EfiVideo', 'efiPanel', 'store32 base pitch 96', 'store32 base width 96'),
            ('EfiVideo', 'efiPanel', 'store32 base width 100', 'store32 base height 100'),
            ('EfiVideo', 'efiPanel', 'store32 base height 104', 'store32 base width 104'),
            ('EfiVideo', 'efiPanel', 'store64 base color 108', 'store64 base color 112'),
            ('EfiVideo', 'efiPanel', 'store64 base 0x3150474b464d5246 120', 'store64 base 0x3150474b464d5247 120'),
            ('EfiVideo', 'efiPanel', 'width < 640', 'width < 639'),
            ('EfiVideo', 'efiPanel', 'width > 4096', 'width > 4095'),
            ('EfiVideo', 'efiPanel', 'height < 480', 'height < 479'),
            ('EfiVideo', 'efiPanel', 'height > 2160', 'height > 2161'),
            ('EfiVideo', 'efiPanel', 'stride < width', 'stride < height'),
            ('EfiVideo', 'efiPanel', 'stride > 4096', 'stride > 4097'),
            ('EfiVideo', 'efiPanel', 'stride * 4', 'stride * 3'),
            ('EfiVideo', 'efiPanel', 'size < bytes', 'size < pitch'),
            ('EfiVideo', 'efiVideoColor', '0x0800080808100120', '0x0810080808000120'),
            ('EfiVideo', 'efiPanel', 'store32 base 4109', 'store32 base 13'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base',
             'if status != 0 goto noVideo\ncall efiVideo boot base\nnoVideo:'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base',
             'call efiVideo boot base\ncall efiVideo boot base'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base\nclose:\nok = call efiExit handle work base get leave systemTable',
             'close:\nok = call efiExit handle work base get leave systemTable\ncall efiVideo boot base'),
            ('EfiLoad', 'efiEnd', 'if ok == 0 goto before',
             'if ok == 0 goto before\ncall efiInvoke get 0 0 0 0 0'),
            ('EfiLoad', 'efiEnd', 'if ok == 0 goto stop',
             'if ok == 0 goto stop\ncall efiInvoke get 0 0 0 0 0'),
            ('EfiLoad', 'efiLoad', 'dtProbe boot base len status', 'dtProbe boot base len 0'),
            ('DiskBoot', 'dtProbe', 'if ramdisk != 0 goto protocol', 'if ramdisk != 2 goto protocol'),
            ('DiskKey', 'dtTag', 'if n != 50 goto skip0', 'if n != 49 goto skip0'),
            ('FwDisk', 'fwRead', 'if id != x goto bad', 'if id == x goto bad'),
            ('FwDisk', 'fwRead', 'if lba > x goto bad', 'if lba >= x goto bad'),
            ('FwDisk', 'fwRead', 'id = bytes >> 9', 'id = bytes >> 10'),
            ('FwDisk', 'fwRead', 'if fn != id goto bad', 'if fn == id goto bad'),
            ('FwDisk', 'fwIdentify_scan', 'store64 ctx x 16', 'store64 ctx x 8'),
            ('FwDisk', 'fwMatch', '0x7ffffffffffff', '0x8000000000000'),
            ('FwDisk', 'fwSide', 'last == 32767', 'last == 32766'),
            ('FwDisk', 'fwSide', 'last != 262143', 'last != 262142'),
            ('FwDisk', 'fwSide', 'call efiInvoke fn p id 0 4096 page', 'call efiInvoke fn p id 1 4096 page'),
            ('FwDisk', 'fwSide', 'if x != m goto bad', 'if x == m goto bad'),
            ('FwDisk', 'fwSide', 'x != last goto bad', 'x != 32767 goto bad'),
            ('FwDisk', 'fwSide', 'last == 32767 goto root', 'last == 262143 goto root'),
            ('FwDisk', 'fwSide', '0x3130574f43525442', '0x3130574f43525443'),
            ('FwDisk', 'fwSide', '0x8000000 goto ordinary', '0x1000000 goto ordinary'),
            ('FwDisk', 'fwSide', '16384 goto ordinary', '8192 goto ordinary'),
            ('FwDisk', 'fwSide', 'page + 40', 'page + 41'),
            ('FwDisk', 'fwSide', 'if x != id goto bad', 'if x == id goto bad'),
            ('FwDisk', 'fwSide', '0x3130544f4f525650', '0x3130544f4f525651'),
            ('FwDisk', 'fwSide', '0x1000000 goto ordinary', '0x2000000 goto ordinary'),
            ('FwDisk', 'fwSide', '0x8000000 goto ordinary\nx = load64 page 16\nif x != 4096', '0x8000000 goto ordinary\nx = load64 page 16\nif x != 8192'),
            ('FwDisk', 'fwSide', '0x1000000 goto ordinary\nx = load64 page 16\nif x != 4096', '0x1000000 goto ordinary\nx = load64 page 16\nif x != 8192'),
            ('FwDisk', 'fwSide', '0x400000 goto ordinary', '0x410000 goto ordinary'),
            ('FwDisk', 'fwSide', 'x != 1 goto ordinary', 'x != 2 goto ordinary'),
            ('FwDisk', 'fwSide', 'gptZero x 4056', 'gptZero x 4055'),
            ('FwDisk', 'fwSide', 'ordinary:\nreturn 0', 'ordinary:\nreturn 1'),
            ('FwDisk', 'fwSide', 'bad:\nreturn 2', 'bad:\nreturn 0'),
            ('FwDisk', 'fwIdentify', 'side = 0', 'side = 1'),
            ('FwDisk', 'fwIdentify_scan', 'x = call fwSide ctx p m', 'x = call fwSide ctx p p'),
            ('FwDisk', 'fwIdentify_scan', 'if x == 0 goto disk', 'if x != 0 goto disk'),
            ('FwDisk', 'fwIdentify_scan', 'if x != 1 goto bad\nif side', 'if x != 2 goto bad\nif side'),
            ('FwDisk', 'fwIdentify_scan', 'if side != 0 goto bad', 'if side == 0 goto bad'),
            ('FwDisk', 'fwIdentify_scan', 'side = 1', 'side = 0'),
            ('FwDisk', 'fwIdentify_scan', 'if chosen != 0 goto bad', 'if chosen == 0 goto bad'),
            ('RootGpt', 'gptSelect_scan', '0xe47d47d8693d798e', '0xe47d47d8693d798f'),
            ('RootGpt', 'gptSelect_scan', 'if key == 0 goto next', 'if key != 0 goto next'),
            ('RootGpt', 'gptSelect_scan', 'call gptEqual u key 16', 'call gptEqual u key 8'),
            ('RootGpt', 'rootPart', 'call gptSelect a limit key', 'call gptSelect a limit 0'),
            ('DiskBoot', 'dtProbe', 'guid = base + 512\nif key == 3 goto filesystem',
             'guid = base + 520\nif key == 3 goto filesystem'),
            ('DiskBoot', 'dtBind', 'guid = base + 512', 'guid = base + 520'),
            ('RootBoot', 'rootLoad', 'call rootPart ctx 0', 'call rootPart ctx ctx'),
            ('DiskBoot', 'dtBind', 'y = load64 base 520', 'y = load64 base 512'),
            ('DiskKey', 'dtUuid_loop', 'q = dst + i', 'q = dst + 0'),
            ('DiskKey', 'dtApply', 'if tag != 33 goto gpt', 'if tag == 33 goto gpt'),
            ('RootGpt', 'gptSelect_scan', 'if key == 1 goto select', 'if key != 1 goto select'),
            ('DiskBoot', 'dtProbe', 'if key == 3 goto filesystem', 'if key != 3 goto filesystem'),
            ('DiskBoot', 'dtProbe', 'call rootPart ctx 1', 'call rootPart ctx guid'),
            ('DiskBoot', 'dtProbe', 'disk = ctx + 80', 'disk = ctx + 88'),
            ('DiskBoot', 'dtProbe', 'call btUuid guid disk', 'call btUuid guid guid'),
            ('DiskBoot', 'dtProbe', 'if ok != 1 goto mismatch', 'if ok == 1 goto mismatch'),
            ('DiskBoot', 'dtProbe', 'return 86', 'return 80'),
            ('DiskRoster', 'dtSibling_scan', 'if x == id goto found', 'if x != id goto found'),
            ('DiskRoster', 'dtNamed_scan', 'if x != len goto next', 'if x == len goto next'),
            ('DiskRoster', 'dtSlot_scan', 'if x == seq goto bad', 'if x != seq goto bad'),
            ('DiskRoster', 'dtAdd', 'store64 h x 40', 'store64 h x 48'),
            ('DiskRoster', 'dtAnchor', 'if off != 5 goto bad', 'if off == 5 goto bad'),
            ('DiskTop', 'dtTopFree_scan', 'if x == off goto bad', 'if x != off goto bad'),
            ('DiskTop', 'dtTopMatch', 'if x != 23 goto bad', 'if x == 23 goto bad'),
            ('DiskTop', 'dtTopEntry', 'if gen < x goto bad', 'if gen > x goto bad'),
            ('DiskTop', 'dtTop', 'store64 h 3 96', 'store64 h 1 96'),
            ('DiskTree', 'dtRootMeta', 'if gen != x goto bad', 'if gen == x goto bad'),
            ('DiskTree', 'dtRootMeta', 'store64 h gen 72', 'store64 h addr 72'),
            ('DiskTree', 'dtReady', 'if left == 0 goto bad', 'if left != 0 goto bad'),
            ('DiskTree', 'dtReady_scan', 'if x != expected goto bad', 'if x == expected goto bad'),
            ('DiskTree', 'dtEntry', 'if owner == 5 goto top', 'if owner != 5 goto top'),
            ('DiskTree', 'dtEntry', 'if owner != selected goto bad', 'if owner == selected goto bad'),
            ('DiskTree', 'dtLocate', 'call dtReady h 3', 'call dtReady h 1'),
            ('DiskTree', 'dtLocate', 'call dtReady h 19', 'call dtReady h 3'),
            ('DiskTree', 'dtLocate', 'selected = load64 h 48', 'selected = load64 h 40'),
            ('DiskTree', 'dtLocate', 'if x == 0 goto bad\nstore64 s selected 120', 'if x != 0 goto bad\nstore64 s selected 120'),
            ('DiskTree', 'dtLocate', 'call bfWalk ctx 5 addr gen level', 'call bfWalk ctx 1 addr gen level'),
            ('DiskTree', 'dtLocate', 'gen = load64 h 72', 'gen = load64 h 64'),
            ('DiskTree', 'dtLocate', 'x = load64 h 96\nif x != 3', 'x = load64 h 96\nif x == 3'),
            ('DiskTree', 'dtLocate', 'call dtReady h 31', 'call dtReady h 19'),
            ('DiskTree', 'dtTree', 'call dtLocate ctx s h', 'call dtLocate ctx s s'),
            ('DiskRoster', 'dtBack', 'if x != seq goto bad', 'if x == seq goto bad'),
            ('DiskNode', 'dtNode', 'if id <= x goto bad', 'if id < x goto bad'),
            ('DiskNode', 'dtNode', 'if size > 4095 goto bad', 'if size > 4096 goto bad'),
            ('DiskNode', 'dtLink', 'expected = stored + 21', 'expected = stored + 20'),
            ('DiskNode', 'dtLink', 'efiCopy dst src size', 'efiCopy dst src stored'),
            ('DiskNames', 'dtRights', '0x81a4', '0x81b6'),
            ('DiskNames', 'dtRights', '0x81ed', '0x89ed'),
            ('DiskNames', 'dtRights', '0x41ed', '0x41ff'),
            ('DiskNames', 'dtRights', '0xa1ff', '0xa1fe'),
            ('DiskNames', 'dtType', 'kind == 0', 'kind == 1'),
            ('DiskNames', 'dtType', 'kind != tag', 'kind == tag'),
            ('DiskNames', 'dtType', 'tag != 1', 'tag != 7'),
            ('DiskNames', 'dtValid', '0x2e2e', '0x2e2f'),
            ('DiskNames', 'dtValid', 'dtUtf p n', 'dtUtf p 1'),
            ('DiskNames', 'dtUtf', '255 < n', '256 < n'),
            ('DiskNames', 'dtUtf_scan', 'x < 194', 'x < 192'),
            ('DiskNames', 'dtUtf_scan', 'lo = 160', 'lo = 128'),
            ('DiskNames', 'dtUtf_scan', 'lo = 144', 'lo = 128'),
            ('DiskNames', 'dtUtf_scan', 'hi = 159', 'hi = 191'),
            ('DiskNames', 'dtUtf_scan', 'hi = 143', 'hi = 191'),
            ('DiskNames', 'dtUtf_scan', '244 < x', '245 < x'),
            ('DiskNames', 'dtUtf_scan', 'need != 0', 'need == 0'),
            ('DiskNames', 'dtUtf_scan', 'x == 47', 'x == 48'),
            ('DiskOrder', 'dtoValid', 'm != 7', 'm == 7'),
            ('DiskOrder', 'dtoPath_loop', 'mode != 2 goto bad', 'mode != 1 goto bad'),
            ('DiskOrder', 'dtoAppend_loop', 'mode != 2 goto test', 'mode != 1 goto test'),
            ('DiskNode', 'dtNode', 'x == 2 goto reserve', 'x == 1 goto reserve'),
            ('DiskNode', 'dtNode', 'mode != 0x41ed', 'mode != 0x41ff'),
            ('DiskNode', 'dtData', 'call dtRights x', 'call dtRights id'),
            ('DiskPack', 'dtMode', '0x2123', '0x2124'),
            ('DiskPack', 'dtMode', '0x464c457f', '0x464c457e'),
            ('DiskPack', 'dtMode', 'rights != 3', 'rights != 1'),
            ('DiskPack', 'dtMode', 'n == 0 goto directory', 'n != 0 goto directory'),
            ('DiskNames', 'dtRights', 'goto link\nreturn 0', 'goto link\nreturn 1'),
            ('DiskPack', 'dtMode', 'plain:\nif rights != 1', 'plain:\nif rights != 3'),
            ('DiskNames', 'dtRef', 'if idx < 2 goto bad', 'if idx < 1 goto bad'),
            ('DiskNames', 'dtPeer', 'dtEqual src dst len', 'dtEqual src src len'),
            ('DiskNode', 'dtReserve', 'store64 row 0 56', 'store64 row 1 56'),
            ('DiskNames', 'dtFind', 'base = h + 0x30000', 'base = h + 8192'),
            ('DiskNames', 'dtFind_scan', 'lo = mid + 1', 'lo = mid + 0'),
            ('DiskNode', 'dtReserve', 'if count >= 8192 goto bad', 'if count > 8192 goto bad'),
            ('DiskNames', 'dtFind', 'if 8192 < count goto bad', 'if 8193 < count goto bad'),
            ('DiskNames', 'dtFind_scan', 'row = mid * 6144', 'row = mid * 4096'),
            ('DiskOrder', 'dtoMerge_loop', 'if cmp == 0 goto bad', 'if cmp == 2 goto bad'),
            ('DiskOrder', 'dtoCompare_loop', 'if x < y goto before', 'if x > y goto before'),
            ('DiskOrder', 'dtOrder', 'if count > 8192 goto bad', 'if count > 8193 goto bad'),
            ('DiskOrder', 'dtOrder', 'call dtoAppend scratch stop dst 1', 'call dtoAppend scratch stop dst 0'),
            ('DiskOrder', 'dtoMerge_loop', 'q = q + 8', 'q = q + 16'),
            ('DiskOrder', 'dtOrder', 'call dtoAppend scratch stop pos 0', 'call dtoAppend scratch stop pos 1'),
            ('DiskPack', 'dtPack', 'if count > 8192 goto bad', 'if count > 8193 goto bad'),
            ('DiskPack', 'dtPack_loop', 'if slot >= count goto bad', 'if slot > count goto bad'),
            ('DiskPack', 'dtPack_loop', 'store8 seen 1', 'store8 seen 0'),
            ('DiskPack', 'dtPack_loop', 'flag = slot * 6144', 'flag = slot * 4096'),
            ('DiskPack', 'dtPack_loop', 'if total > cap goto bad', 'if total < cap goto bad'),
            ('DiskTree', 'dtTree', 'if x != len goto pack', 'if x > len goto pack'),
            ('RootBoot', 'rootLoad', 'if source == 2 goto verify', 'if source == 2 goto bare'),
            ('RootBoot', 'rootLoad', 'if source > 86 goto protocol', 'if source > 85 goto protocol'),
            ('RootBoot', 'rootLoad', 'if source > 86 goto protocol', 'if source > 87 goto protocol'),
            ('DiskKey', 'dtKey_loop', 'seen == 45', 'seen == 41'),
            ('DiskKey', 'dtKey_loop', 'seen == 47', 'seen == 43'),
            ('NvController', 'diskWindow', 'call fwRead ctx lba bytes page', 'call fwRead ctx off bytes page'),
            ('DiskTree', 'dtTree', 'return 82', 'return 2'),
            ('DiskTree', 'dtTree', 'return 83', 'return 2'),
            ('DiskTree', 'dtTree', 'return 84', 'return 2'),
            ('DiskTree', 'dtTree', 'return 85', 'return 2'),
            ('EfiLoad', 'efiStage', '0x100000 src EfiImageBytes', '0x100000 src 0x100000'),
            ('EfiLoad', 'efiStage', 'src = src + EfiImageBytes', 'src = src + 0x100000'),
            ('EfiStation', 'efiCarrier', 'extent != 0x300058', 'extent != 0x100058'),
            ('EfiLoad', 'efiLoad', 'alloc 2 2 EfiImagePages', 'alloc 2 2 256'),
            ('EfiLoad', 'efiLoad', 'free ptr EfiImagePages', 'free ptr 256'),
            ('EfiLoad', 'efiLoad', 'if ok != 1 goto release', 'if ok == 1 goto release'),
            ('EfiOptions', 'efiOptions', 'fn handle guid slot', 'fn guid handle slot'),
            ('EfiOptions', 'efiOptions', 'if base < stop goto bad', 'if base > stop goto bad'),
            ('EfiOptions', 'efiOptions', 'base + 1024', 'base + 512'),
            ('EfiOptions', 'efiOptions', 'base 13 Mbi_flags', 'base 9 Mbi_flags'),
            ('EfiText', 'efiOptionText', 'room = 2047', 'room = 2048'),
            ('EfiText', 'efiOptionText_loop', 'if c < 57344', 'if c < 57343'),
            ('EfiText', 'efiOptionText_loop', 'if room < 3', 'if room < 2'),
            ('EfiText', 'efiOptionText_loop', 'if c != 0 goto bad', 'if c == 0 goto bad'),
            ('EfiLoad', 'efiSnapshot', 'if stride < 40', 'if stride < 32'),
            ('EfiLoad', 'efiSnapshot', 'call efiInventory buffer n stride\nif x != 1 goto bad',
             'call efiInventory buffer n stride'),
            ('EfiMap', 'efiBlock', 'if kind != 2', 'if kind != 7'),
            ('EfiMap', 'efiBlock', 'mbi = base << 12', 'mbi = base << 11'),
            ('EfiMap', 'efiBlock', 'if x != 4109 goto loader', 'if x != 13 goto loader'),
            ('EfiMap', 'efiBlock', 'bar = load64 mbi 88', 'bar = load32 mbi 88'),
            ('EfiMap', 'efiBlock', 'bar = bar >> 12', 'bar = bar >> 11'),
            ('EfiMap', 'efiBlock', 'if bar >= limit goto loader', 'if bar > limit goto loader'),
            ('EfiMap', 'efiBlock', 'pitch = load32 mbi 96', 'pitch = load32 mbi 100'),
            ('EfiMap', 'efiBlock', 'height = load32 mbi 104', 'height = load32 mbi 100'),
            ('EfiMap', 'efiBlock', 'stop = pitch * height', 'stop = pitch * pitch'),
            ('EfiMap', 'efiBlock', 'stop = stop + 4095', 'stop = stop + 4091'),
            ('EfiMap', 'efiBlock', 'stop = stop >> 12', 'stop = stop >> 13'),
            ('EfiMap', 'efiBlock', 'stop = bar + stop', 'stop = first + stop'),
            ('EfiMap', 'efiBlock', 'if first >= stop goto loader', 'if first > stop goto loader'),
            ('EfiMap', 'efiBlock', 'if kind != 11 goto bad', 'if kind != 7 goto bad'),
            ('EfiMap', 'efiBlock', 'if attr >= 0x8000000000000000 goto bad', 'if attr > 0x8000000000000000 goto bad'),
            ('EfiMap', 'efiBlock', 'if attr >= 0x8000000000000000 goto visit', 'if attr > 0x8000000000000000 goto visit'),
            ('EfiMap', 'efiBlock', 'if x < pages goto bad', 'if x < first goto bad'),
            ('EfiMap', 'efiBlock', 'limit 256 1024 ok', 'limit 256 1023 ok'),
            ('EfiMap', 'efiBlock', 'if low > 768 goto bad', 'if low > 769 goto bad'),
            ('EfiMap', 'efiBlock', 'marks = marks + 768', 'marks = marks + 767'),
            ('EfiMap', 'efiBlock', 'top = base + 262144', 'top = base + 262143'),
            ('EfiMap', 'efiErase', 'left = 262912', 'left = 262144'),
            ('EfiMap', 'efiInventory', 'need = 262912', 'need = 262144'),
            ('EfiMap', 'efiInventory_scan', 'need = need - used', 'need = used - need'),
            ('EfiCover', 'efiCover', 'if ok != 1', 'if ok != 0'),
            ('EfiCover', 'efiCover_loop', 'store8 ptr 1', 'store8 ptr 0'),
            ('EfiLoad', 'efiEnd', 'key = load64 work EfiWork_key', 'key = load64 work EfiWork_bytes'),
            ('EfiLoad', 'efiEnd', 'if status != 0 goto stop', 'if status != 0 goto enter'),
            ('EfiLoad', 'efiEnd', 'if status == 0 goto admit', 'if status != 0 goto admit'),
            ('EfiLoad', 'efiLoad', 'if base > 0x80000000', 'if base > 0x80001000'),
            ('EfiLoad', 'efiStage', 'module = base + 0x111000', 'module = base + 0x11000'),
            ('EfiLoad', 'efiSnapshot', 'get size buffer key width version',
             'get size buffer key version width'),
            ('EfiLoad', 'efiLoad', 'store64 base status 200', 'store64 base 0 200'),
            ('EfiRamdisk', 'efiRamdisk', '0x5568e42700140304', '0x5568e42700140303'),
            ('EfiRamdisk', 'efiRamdisk', '0x800000000000000e', '0x8000000000000003'),
            ('EfiRamdisk', 'efiRamdisk', 'if path != x', 'if path == x'),
            ('EfiRamdisk', 'efiRamdisk', 'iface path 0 n dst', 'iface path 1 n dst'),
            ('EfiRamdisk', 'efiRamdisk', 'if x != len goto bad', 'if x > len goto bad'),
            ('RootBoot', 'rootLoad', 'if source == 1 goto verify', 'if source == 2 goto verify'),
            ('RootBoot', 'rootLoad', 'if source < 78 goto protocol', 'if source < 77 goto protocol'),
            ('NvQueue', 'nvEncode', 'kind == 6 goto extent', 'kind == 5 goto extent'),
            ('NvQueue', 'nvEncode', 'kind == 7 goto secondary', 'kind == 6 goto secondary'),
            ('NvQueue', 'nvEncode', 'store32 p 2 4', 'store32 p 1 4'),
            ('NvQueue', 'nvSubmit', 'kind > 7', 'kind > 6'),
            ('NvQueue', 'nvSubmit', 'kind == 7 goto start', 'kind == 6 goto start'),
            ('NvQueue', 'nvDesignated', '0x1b36', '0x1b37'),
            ('NvQueue', 'nvDesignated', '0x2d4743544d524f46', '0x2d4743544d524f47'),
            ('NvQueue', 'nvDesignated', '0x302d454d554c4f56', '0x302d454d554c4f57'),
            ('NvQueue', 'nvDesignated', '0x31303030', '0x31303031'),
            ('NvQueue', 'nvSecondary', 'count == 32768', 'count == 32767'),
            ('NvQueue', 'nvSecondary', 'count != 262144', 'count != 262143'),
            ('NvQueue', 'nvSecondary', 'geometry = 1', 'geometry = 2'),
            ('NvQueue', 'nvSecondary', 'geometry = 2', 'geometry = 1'),
            ('NvQueue', 'nvSecondary', 'return geometry', 'return 1'),
            ('NvQueue', 'nvSecondary', 'return geometry\nbad:\nreturn 0', 'return geometry\nbad:\nreturn 2'),
            ('NvQueue', 'nvSecondary', 'n != count', 'n == count'),
            ('NvQueue', 'nvSecondary', 'fmt >= 16', 'fmt > 16'),
            ('NvQueue', 'nvSecondary', 'fmt > n', 'fmt < n'),
            ('NvQueue', 'nvSecondary', 'load16 slot 128', 'load16 slot 129'),
            ('NvQueue', 'nvSecondary', 'n != 9', 'n != 12'),
            ('RootBoot', 'nvPort', 'bar & 16383', 'bar & 8191'),
            ('RootBoot', 'nvPort', 'bar + 16384', 'bar + 8192'),
            ('RootBoot', 'nvPort', 'if f < limit goto bad', 'if f > limit goto bad'),
            ('RootBoot', 'nvAttach', 'ok < 2 goto bad', 'ok < 1 goto bad'),
            ('RootBoot', 'nvAttach', 'nvSubmit ctx 7 0', 'nvSubmit ctx 1 0'),
            ('RootBoot', 'nvAttach', 'ok == 0 goto ordinary', 'ok != 0 goto ordinary'),
            ('RootBoot', 'nvAttach', 'return 87', 'return 0'),
            ('RootBoot', 'nvAttach', 'ok == 1 goto accepted', 'ok == 0 goto accepted'),
            ('RootBoot', 'nvAttach', 'ok != 2 goto bad', 'ok != 3 goto bad'),
            ('RootBoot', 'nvAttach', 'accepted:\nreturn ok', 'accepted:\nreturn 1'),
            ('RootBoot', 'nvOffer', 'x != 2 goto done', 'x != 3 goto done'),
            ('RootBoot', 'nvOffer', 'store64 base 0 208', 'store64 base 1 208'),
            ('RootBoot', 'nvOffer', 'store64 base 0 216', 'store64 base 1 216'),
            ('RootBoot', 'nvOffer', 'x == 1 goto probe', 'x == 3 goto probe'),
            ('RootBoot', 'nvOffer', 'state == 0 goto disable', 'state == 2 goto disable'),
            ('RootBoot', 'nvOffer', 'state == 1 goto verify', 'state == 3 goto verify'),
            ('RootBoot', 'nvOffer', 'state != 2 goto bad', 'state != 3 goto bad'),
            ('RootBoot', 'nvOffer', 'tag = 0x3130564e4d524f46', 'tag = 0x3230564e4d524f46'),
            ('RootBoot', 'nvOffer', 'tag = 0x3230564e4d524f46', 'tag = 0x3130564e4d524f46'),
            ('RootBoot', 'nvOffer', 'store64 base tag 208', 'store64 base state 208'),
            ('RootBoot', 'nvOffer', '0x406 goto bad', '0x402 goto bad'),
            ('RootBoot', 'nvOffer', 'store64 base bar 216', 'store64 base ctx 216'),
            ('RootBoot', 'nvOffer', 'x = call nvOff bar', 'store64 base bar 216\nx = call nvOff bar'),
            ('RootBoot', 'nvOffer', 'invalid:\nreturn 87', 'invalid:\nreturn 86'),
            ('RootBoot', 'rootExpand', 'return 76', 'return 77'),
            ('RootBoot', 'rootExpand', 'return 77', 'return 76'),
            ('RootBoot', 'rootLoad', 'if ok != 0 goto reject', 'if ok == 0 goto reject'),
            ('NvQueue', 'nvEncode', 'store32 p 2 0', 'store32 p 1 0'),
            ('NvQueue', 'nvEncode', 'store32 p 7 48', 'store32 p 8 48'),
            ('NvQueue', 'nvWait_poll', 'call efiFail 73', 'call efiFail 74'),
            ('NvQueue', 'nvWait_poll', 'call efiFail 74', 'call efiFail 73'),
            ('NvQueue', 'nvWait_poll', 'if v != phase', 'if v == phase'),
            ('NvQueue', 'nvSubmit_start', 'phase = phase ^ 1', 'phase = phase ^ 0'),
            ('NvController', 'nvBar', '0x00101b36', '0x00111b36'),
            ('NvController', 'nvSize', 'if n != 9', 'if n != 12'),
            ('NvQueue', 'nvEncode', 'store32 p 127 48', 'store32 p 128 48'),
            ('NvQueue', 'nvEncode', 'ptr = q + 0x40000', 'ptr = q + 0x30000'),
            ('NvGrant', 'nvWidth', 'tag < 5', 'tag < 4'),
            ('NvController', 'nvList', 'page = ctx + 0xbf000', 'page = ctx + 0xc0000'),
            ('NvController', 'diskWindow', 'room < bytes', 'room < 512'),
            ('NvController', 'diskWindow', 'bytes != 65536', 'bytes != 61440'),
            ('BtMap', 'btRead', 'if limit < size', 'if limit > size'),
            ('BtMap', 'btAt', 'if x != whereAt goto misplaced', 'if x == whereAt goto misplaced'),
            ('BtMap', 'btPolicy', 'if c == 0 goto bad\nreturn 2', 'if c == 1 goto bad\nreturn 2'),
            ('BtMap', 'btAgree', 'gptEqual p q 4040', 'gptEqual p q 4032'),
            ('BtMap', 'btQuorum', 'btAt c 0x4000000000', 'btAt c 0x4000000'),
            ('BtMap', 'btQuorum', 'btAgree b c', 'btAgree b b'),
            ('BtMap', 'btSelect', 'if size < 0x4000001000', 'if size < 0x4000000000'),
            ('BtMap', 'btSelect', 'diskRead ctx 0x4000000000 c\nif ok != 1 goto bad',
             'diskRead ctx 0x4000000000 c\nif ok != 1 goto primary'),
            ('BtMap', 'btSelect', 'if x != size goto bad\nif s == a', 'if x > size goto bad\nif s == a'),
            ('BtMap', 'btOpen', 'btSelect ctx\nif s == 0 goto bad', 'btSelect ctx\nif s != 0 goto bad'),
            ('BtMap', 'btSuper', 'if x != whereAt goto bad', 'if x == whereAt goto bad'),
            ('BtMap', 'btSuper', '0xfffffffffffffc8c', '0xfffffffffffffc88'),
            ('BtMap', 'btRead', 'bcVerify ctx off dst size', 'bcVerify ctx off dst limit'),
            ('BtFile', 'bfItem', '0x8dbfc2d2', '0x8dbfc2d3'),
            ('BtFile', 'bfItem', 'if id < 256 goto bad', 'if id < 255 goto bad'),
            ('BtFile', 'bfIndex', 'if id != 7 goto regular', 'if id != 5 goto regular'),
            ('BtFile', 'btFile_component', 'call bfChecks ctx s', 'call bfChecks ctx ctx'),
            ('BtChecks', 'btRemember', 'if logical < frontier', 'if logical > frontier'),
            ('BtChecks', 'btVerify_scan', 'rootCrc ptr 4096', 'rootCrc ptr 4095'),
            ('BtChecks', 'btVerify_scan', 'if x != crc goto bad', 'if x == crc goto bad'),
            ('BtFrame', 'btTail_scan', 'if x != 0 goto bad', 'if x == 0 goto bad'),
            ('BtFrame', 'btInflate', 'if want > 131072', 'if want > 131073'),
            ('BtZip', 'bzWindow', 'if tail >= 4096', 'if tail > 4096'),
            ('BtZip', 'bzRegular', 'if disk > 131072', 'if disk > 131073'),
            ('BtZip', 'bzRegular', 'if n >= count', 'if n > count'),
            ('BtZip', 'bzRegular', 'if ok != ram goto bad', 'if ok == ram goto bad'),
            ('BtZip', 'bzRegular', 'ok = delta + n', 'ok = n + n'),
            ('BtFile', 'bfBlocks_sector', 'if x > n goto bad', 'if x < n goto bad'),
            ('RootGpt', 'gptSelect_scan', 'if root != 0', 'if root == 0'),
            ('RootGpt', 'rootPart', 'call gptTables h k a b', 'call gptTables h k a a'),
            ('BtMap', 'btLeaf', 'left = count - 1', 'left = count - 2'),
            ('BtMap', 'btLeaf_scan', 'if offset < floor', 'if offset > floor'),
            ('BtMap', 'btLeaf_scan', 'if seen != 7 goto bad', 'if seen != 3 goto bad'),
            ('BtMap', 'btLeaf_scan', 'btSame slot boot', 'btSame slot slot'),
            ('BtMap', 'btSame', 'n = 7', 'n = 6'),
            ('BtMap', 'btFollowing', 'x = load64 prev 40', 'x = load64 prev 24'),
            ('BtMap', 'btOpen', 'x = x - 17', 'x = x - 16'),
            ('BtStripe', 'btChunk', 'if kind == 34', 'if kind == 33'),
            ('BtStripe', 'btChunk', 'if second < y', 'if second > y'),
            ('BtStripe', 'btChunk', 'item + 96', 'item + 64'),
            ('BtPair', 'bpRead_loop', 'if ok != 1 goto bad', 'if ok == 1 goto bad'),
            ('BtPair', 'btPair', 'if mirror != 1', 'if mirror == 1'),
            ('BtPair', 'btPair_words', 'if a != b goto bad', 'if a == b goto bad'),
            ('BtMap', 'btLookup_scan', 'tag != kind', 'tag == kind'),
            ('BtMap', 'btChecksum', 'actual != expected', 'actual == expected'),
            ('BtFile', 'bfExtent', 'if x != off', 'if x == off'),
            ('RootDigest', 'rootMatch_compare', 'if x != y goto bad', 'if x == y goto bad'),
            ('RootBoot', 'rootLoad', 'if size != n', 'if size == n'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto stop', 'if ok == 1 goto stop'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto digest', 'if ok == 1 goto digest'),
            ('EfiLoad', 'efiStage', 'call efiCopy table src 72', 'call efiCopy table src 32'),
            ('EarlyFrame', 'earlyRecord_check', 'if left < total', 'if left > total'),
            ('EarlyFrame', 'earlyRecord_byteLoop', 'if name != 11', 'if name != 12'),
            ('EarlyFrame', 'earlySplit_record', 'if left < 110', 'if left < 109'),
            ('EarlyFrame', 'earlySplit_trailer', 'pos = pos + 124', 'pos = pos + 120'),
            ('EarlyFrame', 'earlySplit_pad', 'prefix | pos', 'prefix | left'),
            ('RootBoot', 'rootExpand', 'if prefix >= want', 'if prefix > want'),
            ('RootBoot', 'rootExpand', 'remain = n - start', 'remain = n - prefix'),
            ('RootBoot', 'rootExpand', 'plain = want - prefix', 'plain = want - start'),
            ('RootBoot', 'rootExpand', 'if ok != 1 goto frame', 'if ok == 1 goto frame'),
            ('RootBoot', 'rootExpand', 'if ok != 1 goto mismatch', 'if ok == 1 goto mismatch'),
            ('RootBoot', 'rootExpand', 'store32 base endp 68', 'store32 base module 68'),
            ('ZBits', 'zStart', 'if m == 0 goto bad', 'if m == 1 goto bad'),
            ('ZFse', 'zFseRead', 'if 52 < maxSymbol', 'if 53 < maxSymbol'),
            ('ZTables', 'zSeqTable', 'if kind == 1 goto offset', 'if kind == 2 goto offset'),
            ('ZTree', 'zTree', 'store64 ctx 0 128', 'store64 ctx 1 128'),
            ('ZLiterals', 'zLiterals', 'kind = h & 3', 'kind = h & 1'),
            ('ZEmit', 'zMove', 'if room < n goto bad', 'if room > n goto bad'),
            ('ZSequences', 'zSequences', 'if n == 0 goto empty', 'if n == 1 goto empty'),
            ('ZContent', 'zContent', 'if n < 32 goto short', 'if n < 31 goto short'),
            ('ZFrame', 'zExpected', 'size = size + 256', 'size = size + 255'),
            ('ZFrame', 'zBegin', 'x = flag & 11', 'x = flag & 3'),
            ('ZFrame', 'zCeiling', 'if size > 0x20000', 'if size > 0x20001'),
            ('ZFrame', 'zBlock', 'if limit < q goto bad', 'if limit > q goto bad'),
            ('ZFrame', 'zFinish', 'if x != want goto bad', 'if x == want goto bad'),
            ('ZFrame', 'zFrame_next', 'if bit == 0 goto next', 'if bit == 1 goto next'),
        ]
        self.reject_flows(cases)

    def test_sparse_flows(self):
        self.reject_flows((
            ('DiskGaps', 'dsZero', 'cursor > stop', 'cursor >= stop'),
            ('DiskGaps', 'dsZero', 'stop > size', 'stop < size'),
            ('DiskGaps', 'dsZero', 'p = p + cursor', 'p = p + stop'),
            ('DiskGaps', 'dsZero_clear', 'store64 p 0', 'store64 p 1'),
            ('DiskGaps', 'dsZero_clear', 'store8 p 0', 'store8 p 1'),
            ('DiskGaps', 'dsZero_clear', 'store64 s stop 72', 'store64 s stop 64'),
            ('DiskGaps', 'dsUntil', 'cursor & 4095', 'cursor & 2047'),
            ('DiskGaps', 'dsUntil', 'x & 0x200', 'x & 0x100'),
            ('DiskSparse', 'dsCharge', 'amount > left', 'amount < left'),
            ('DiskSparse', 'dsCharge', 'left - amount', 'left + amount'),
            ('DiskSparse', 'dsData', 'off >= x', 'off > x'),
            ('DiskSparse', 'dsData', 'call dsUntil s off', 'call dsUntil s n'),
            ('DiskSparse', 'dsData', 'amount = load64 p 45', 'amount = load64 p 29'),
            ('DiskSparse', 'dsData', 'amount = load64 p 8', 'amount = load64 p 0'),
            ('DiskSparse', 'dsData', 'call dsCharge row amount', 'call dsCharge row n'),
            ('DiskSparse', 'dsClose', 'regular:\nx = load64 row 72', 'regular:\nx = load64 row 64'),
            ('DiskPrealloc', 'dsPre', 'if x != ram', 'if x == ram'),
            ('DiskPrealloc', 'dsPre', 'if x < addr', 'if x > addr'),
            ('DiskPrealloc', 'dsPre', 'ram - delta', 'ram + delta'),
            ('DiskPrealloc', 'dsPre', 'x >= 4096', 'x > 4096'),
            ('DiskPrealloc', 'dsPre', 'btLookup ctx addr ram 1', 'btLookup ctx addr count 1'),
            ('DiskPrealloc', 'dsPre', 'return count', 'return room'),
            ('DiskNode', 'dtComplete', 'call dsClose row s', 'call dsClose h s'),
            ('DiskNode', 'dtNode', 'stored = load64 p 24', 'stored = load64 p 16'),
            ('DiskNode', 'dtNode', 'store64 row stored 72', 'store64 row size 72'),
            ('DiskNode', 'dtData', 'dsData row s off p n', 'dsData row s id p n'),
        ))

    def test_sparse_certificates(self):
        # Reverse the debit guard or fill with an outstanding balance.
        # Source and plan agree, but the independent branch laws must veto both.
        self.coordinated('DiskSparse', 'DiskSparsePlan', (
            ('dsPaymentChecked', ('amount > left', 'amount < left'),
             ('lt left amount no (store', 'lt amount left no (store')),
            ('dsSettledChecked', ('regular:\nx = load64 row 72\nif x != 0',
                                  'regular:\nx = load64 row 72\nif x == 0'),
             (':= eq left z fill bad', ':= eq left z bad fill')),
        ))
        self.coordinated('DiskGaps', 'DiskGapsPlan', (
            ('dsAbsentAt', ('x & 0x200', 'x & 0x100'),
             ('dsFeature : W64 := 0x200', 'dsFeature : W64 := 0x100')),
        ))
        self.coordinated('DiskPrealloc', 'DiskPreallocPlan', (
            ('dsTrimExclusiveAt', ('x >= 4096', 'x >= 4097'),
             ('dsTrimExclusive : W64 := 0x1000', 'dsTrimExclusive : W64 := 0x1001')),
        ))

    def test_catalog_flows(self):
        self.reject_flows([
            ('BtCatalog', 'bxAdd', '8191 < used', '8192 < used'),
            ('BtCatalog', 'bxAdd', 'btSame temp y', 'btSame temp temp'),
            ('BtCatalog', 'bxAdd', 'y = total - sum', 'y = total - x'),
            ('BtCatalog', 'bxAdd', 'dest = ctx + 0x8300000', 'dest = ctx + 0x8300040'),
            ('BtCatalog', 'bxAdd', 'btFollowing dest', 'btFollowing temp'),
            ('BtCatalog', 'bxLeaf', '155 < count', '156 < count'),
            ('BtCatalog', 'bxLeaf', 'store64 st x 24', 'store64 st x 16'),
            ('BtCatalog', 'bxLeaf_scan', 'offset < floor', 'offset > floor'),
            ('BtCatalog', 'bxLeaf_scan', 'call bxAdd ctx key payload n', 'call bxAdd ctx key payload offset'),
            ('BtCatalog', 'bxFind', '8192 < count', '8193 < count'),
            ('BtCatalog', 'bxFind_search', 'slot + 0x8300000', 'slot + 0x8300040'),
            ('BtCatalog', 'bxFind_search', 'off < x goto hit', 'off > x goto hit'),
            ('BtCatalog', 'bxFind_search', 'btTranslate slot off size', 'btTranslate slot off kind'),
            ('BtCatalog', 'bxSeal', '8192 < used', '8193 < used'),
            ('BtCatalog', 'bxSeal', 'seen != 7', 'seen != 3'),
            ('BtCatalog', 'bxSeal', 'charged != declared', 'charged == declared'),
            ('BtCatalog', 'bxSeal', 'store64 ctx used 2176', 'store64 ctx used 2168'),
            ('BtCatalog', 'bxIndex', 'level != 1', 'level != 2'),
            ('BtCatalog', 'bxIndex', '493 < count', '494 < count'),
            ('BtCatalog', 'bxIndex', 'cursor = ctx + 0x8390000', 'cursor = ctx + 0x8380000'),
            ('BtCatalog', 'bxIndex', 'count * 33', 'count * 32'),
            ('BtCatalog', 'bxIndex', 'bfCopy cursor first n', 'bfCopy first cursor n'),
            ('BtCatalog', 'bxIndex_scan', 'epoch < gen', 'epoch > gen'),
            ('BtCatalog', 'bxIndex_scan', 'btNode ctx addr gen 0 3', 'btNode ctx addr epoch 0 3'),
            ('BtCatalog', 'bxIndex_scan', 'bfOrder cursor first', 'bfOrder cursor cursor'),
            ('BtCatalog', 'bxIndex_scan', 'cursor + 33', 'cursor + 32'),
            ('BtMap', 'btSuper', 'if x == 0 goto capacity', 'if x != 0 goto capacity'),
            ('BtMap', 'btSuper', '16384 goto bad\nx = ctx', '4096 goto bad\nx = ctx'),
            ('BtMap', 'btLookup', '32 < left', '33 < left'),
            ('BtMap', 'btLookup', 'tag = ctx + 0x87000', 'tag = ctx + 0x87008'),
            ('BtMap', 'btLookup', 'tag != 16384', 'tag != 4096'),
            ('BtMap', 'btLookup', 'bxFind ctx off size kind left', 'bxFind ctx off size kind tag'),
            ('BtMap', 'btOpen', 'store64 ctx 0 2176', 'store64 ctx 1 2176'),
            ('BtMap', 'btOpen', 'depth = load8 s 199', 'depth = load8 s 198'),
            ('BtMap', 'btOpen', 'bxIndex ctx node depth', 'bxIndex ctx node 0'),
        ])

    def test_leaf_flows(self):
        self.reject_flows((
            ('EfiMap', 'efiDevice', 'device & 16383', 'device & 8191'),
            ('EfiMap', 'efiDevice', 'device < 0xc0000000', 'device < 0x80000000'),
            ('EfiMap', 'efiDevice', 'device >> 21', 'device >> 20'),
            ('EfiMap', 'efiDevice', 'start << 9', 'start << 8'),
            ('EfiMap', 'efiDevice', 'edge = start + 512', 'edge = start + 4'),
            ('EfiMap', 'efiDevice', 'edge = start + 4', 'edge = start + 3'),
            ('EfiMap', 'efiDevice', 'start >= limit', 'start > limit'),
            ('EfiMap', 'efiDevice', 'first >= edge', 'first > edge'),
            ('EfiMap', 'efiDevice', 'if x != 11 goto bad', 'if x != 7 goto bad'),
            ('EfiMap', 'efiDevice', 'x >= 0x8000000000000000', 'x > 0x8000000000000000'),
            ('PciPlace', 'pciPlace', 'bar < 0x80000000', 'bar < 0x40000000'),
            ('PciPlace', 'pciPlace', 'bar < 0xe0000000', 'bar < 0xf0000000'),
            ('NvController', 'nvBar', 'lo & 0x3fff', 'lo & 0x1fff'),
            ('NvController', 'nvBar', 'bar >= 0x10000000000', 'bar > 0x10000000000'),
            ('RootBoot', 'nvPort', 'bar & 0xffe00000', 'bar & 0xffffc000'),
            ('RootBoot', 'nvPort', 'limit = first + 0x200000', 'limit = first + 16384'),
            ('RootBoot', 'nvPort', 'if first < x goto bad', 'if first > x goto bad'),
            ('RootBoot', 'nvPort', 'if first >= x goto good', 'if bar >= x goto good'),
        ))

    def test_pci_flows(self):
        self.reject_flows((
            ('PciPlace', 'pciPlace', 'load64 w 32', 'load64 w 40'),
            ('PciPlace', 'pciPlace', 'bus > 255', 'bus > 256'),
            ('PciPlace', 'pciPlace', 'dev > 31', 'dev > 32'),
            ('PciPlace', 'pciPlace', 'fn > 7', 'fn > 8'),
            ('PciPlace', 'pciPlace', 'dev << 11', 'dev << 12'),
            ('PciPlace', 'pciPlace', 'fn << 8', 'fn << 9'),
            ('PciPlace', 'pciPlace', 'slot == 0', 'slot == 1'),
            ('PciPlace', 'pciPlace', 'load32 w 72', 'load32 w 68'),
            ('PciPlace', 'pciPlace', 'load8 w 78', 'load8 w 79'),
            ('PciPlace', 'pciPlace', 'lo & 0x3fff', 'lo & 0x1fff'),
            ('PciPlace', 'pciPlace', 'store64 w bar 88', 'store64 w bar 80'),
            ('PciProbe', 'pciPick', 'w + 24', 'w + 32'),
            ('PciProbe', 'pciPick', 'io PickIo_read', 'io PickIo_location'),
            ('PciProbe', 'pciPick', 'io 2 0 6 target', 'io 2 0 5 target'),
            ('PciProbe', 'pciPick', 'io PickIo_location', 'io PickIo_read'),
            ('PciProbe', 'pciPick', 'io seg bus dev funptr', 'io seg dev bus funptr'),
            ('PciProbe', 'pciPick', 'funptr = w + 56', 'funptr = w + 48'),
            ('PciProbe', 'pciPick', '0x00101b36 goto ignore', '0x00111b36 goto ignore'),
            ('PciRoute', 'pciRoute', 'base 1 224', 'base 0 224'),
            ('PciRoute', 'pciRoute', 'load64 boot 176', 'load64 boot 152'),
            ('PciRoute', 'pciRoute', 'load64 boot 152', 'load64 boot 176'),
            ('PciRoute', 'pciRoute', 'n > 1024', 'n > 1032'),
            ('PciRoute', 'pciRoute', 'n & 7', 'n & 3'),
            ('PciRoute', 'pciRoute', 'chosen = 0', 'chosen = 256'),
            ('PciRoute', 'pciRoute_scan', 'slot == 0 goto next', 'slot == 0 goto bad'),
            ('PciRoute', 'pciRoute_scan', 'slot < 256', 'slot < 1'),
            ('PciRoute', 'pciRoute_scan', 'chosen != 0', 'chosen == 0'),
            ('PciRoute', 'pciRoute_scan', 'bar = load64 w 88', 'bar = load64 w 80'),
            ('PciRoute', 'pciRoute_scan', 'chosen = slot', 'chosen = h'),
            ('PciRoute', 'pciRoute_scan', 'buf = buf + 8', 'buf = buf + 16'),
            ('PciRoute', 'pciRoute_scan', 'base chosen 224', 'base chosen 232'),
            ('EfiLoad', 'efiLoad', 'call pciRoute boot base', 'call pciRoute base boot'),
            ('EfiLoad', 'efiLoad', 'call pciRoute boot base', 'call pciRoute boot base\ncall pciRoute boot base'),
            ('NvController', 'nvBar', 'slot < 0x100', 'slot < 0x80'),
            ('NvController', 'nvBar', 'slot & 255', 'slot & 127'),
            ('NvController', 'nvBar', 'nvConfig slot', 'nvConfig 0x100'),
            ('NvController', 'nvBar', 'slot | 8', 'slot | 4'),
            ('NvController', 'nvBar', 'slot | 12', 'slot | 8'),
            ('NvController', 'nvBar', 'slot | 16', 'slot | 20'),
            ('NvController', 'nvBar', 'slot | 20', 'slot | 16'),
            ('RootBoot', 'nvConfirm', 'nvBar slot', 'nvBar 0x100'),
            ('RootBoot', 'nvConfirm', 'load64 base 232', 'load64 base 224'),
            ('RootBoot', 'nvConfirm', 'x != bar', 'x == bar'),
            ('RootBoot', 'nvOffer', 'slot == 0 goto done', 'slot == 0 goto invalid'),
            ('RootBoot', 'nvOffer', 'request = slot | 4', 'request = slot | 8'),
            ('RootBoot', 'nvOffer', 'nvConfig request', 'nvConfig slot'),
            ('RootBoot', 'nvOffer', 'disable:\ncall nvCommand slot', 'disable:\ncall nvCommand request'),
            ('RootBoot', 'rootLoad', 'bare:\nslot = load64 base 224', 'bare:\nslot = load64 base 232'),
            ('RootBoot', 'rootLoad', 'request = slot | 4\ncall nvCommand request\nok = call nvEnable', 'request = slot | 8\ncall nvCommand request\nok = call nvEnable'),
        ))

    def test_pci_certificates(self):
        # Make the same comparison vacuous in the procedure and its plan.
        # Only the independent occupied-slot and stale-BAR laws remain.
        self.coordinated('PciRoute', 'PciRoutePlan', (
            ('pciUniqueChecked', ('if chosen != 0', 'if chosen != chosen'),
             ('eq chosen zero (read', 'eq chosen chosen (read')),
        ))
        self.coordinated('RootBoot', 'PvOfferPlan', (
            ('pvStaleChecked', ('if x != bar', 'if x != x'),
             ('eq expected observed (check', 'eq expected expected (check')),
        ))

    def test_selector_flows(self):
        self.reject_flows((
            ('SubvolFields', 'siField', 'if n < 8 goto bad', 'if n < 7 goto bad'),
            ('SubvolFields', 'siField', 'if n == 8 goto short', 'if n == 9 goto short'),
            ('SubvolFields', 'siField', 'if x != 0x64696c6f76627573', 'if x != 0x64696c6f76627572'),
            ('SubvolFields', 'siField', 'if c != 61', 'if c != 60'),
            ('SubvolFields', 'siField', 'if n < 12', 'if n < 11'),
            ('SubvolFields', 'siField', 'q = p + 9', 'q = p + 8'),
            ('SubvolFields', 'siField', 'm = n - 9', 'm = n - 8'),
            ('SubvolFields', 'siField', 'if n != 9', 'if n != 8'),
            ('SubvolFields', 'siField', 'if c != 64', 'if c != 65'),
            ('SubvolFields', 'siPair', 'if a == 1 goto path', 'if a == 2 goto path'),
            ('SubvolFields', 'siPair', 'if b != 1 goto bad', 'if b != 2 goto bad'),
            ('SubvolFields', 'siPair', 'if a < 256', 'if a < 255'),
            ('SubvolFields', 'siPair', 'if b < 256', 'if b < 255'),
            ('SubvolFields', 'siWidth_scan', 'if c == 44', 'if c == 45'),
            ('SubvolFields', 'siRead_scan', 'call siWidth p n', 'call siWidth p seen'),
            ('SubvolFields', 'siRead_scan', 'if w == 0 goto bad', 'if w == 1 goto bad'),
            ('SubvolFields', 'siRead_scan', 'call siField p w', 'call siField p n'),
            ('SubvolFields', 'siRead_scan', 'token = 2', 'token = 1'),
            ('SubvolFields', 'siRead_scan', 'call siPair owner x', 'call siPair owner owner'),
            ('SubvolFields', 'siRead_scan', 'call sfPolicy p w', 'call sfPolicy p n'),
            ('SubvolFields', 'siRead_scan', 'if token == 0 goto bad', 'if token == 1 goto bad'),
            ('SubvolFields', 'siRead_mark', 'x = seen & token', 'x = seen | token'),
            ('SubvolFields', 'siRead_mark', 'seen = seen | token', 'seen = seen & token'),
            ('SubvolFields', 'siRead_mark', 'w = w + 1', 'w = w + 2'),
            ('SubvolFields', 'siRead_mark', 'n = n - w', 'n = n - 1'),
            ('SubvolFields', 'siRead_mark', 'if owner == 0 goto bad', 'if owner == 1 goto bad'),
            ('SubvolNumber', 'siNumber', 'if n < 3', 'if n < 2'),
            ('SubvolNumber', 'siNumber', 'if 20 < n', 'if 21 < n'),
            ('SubvolNumber', 'siNumber', 'if c == 48', 'if c == 49'),
            ('SubvolNumber', 'siNumber_loop', 'if c < 48', 'if c < 47'),
            ('SubvolNumber', 'siNumber_loop', 'if 57 < c', 'if 58 < c'),
            ('SubvolNumber', 'siNumber_loop', 'if 0x199999999999997f < v', 'if 0x1999999999999980 < v'),
            ('SubvolNumber', 'siNumber_loop', 'v = v * 10', 'v = v * 11'),
            ('SubvolNumber', 'siNumber_loop', 'if v < 256', 'if v < 255'),
            ('DiskKey', 'dtApply', 'if tag != 8 goto explicit', 'if tag != 4 goto explicit'),
            ('DiskKey', 'dtApply', 'n = n - 10', 'n = n - 9'),
            ('DiskKey', 'dtApply', 'call siRead p n base', 'call siRead p n p'),
            ('DiskKey', 'dtApply', 'if x == 0 goto duplicate', 'if x != 0 goto duplicate'),
            ('DiskKey', 'dtApply', 'store64 base x 528', 'store64 base x 520'),
            ('DiskTree', 'dtTree', 'owner = load64 s 120', 'owner = load64 s 112'),
            ('DiskTree', 'dtTree', 'x = load64 base 528', 'x = load64 base 520'),
            ('DiskTree', 'dtTree', 'if x == 1 goto selected', 'if x == 2 goto selected'),
            ('DiskTree', 'dtTree', 'if x != owner goto index', 'if x == owner goto index'),
            ('EarlyFrame', 'earlySingle', 'q = p + 14', 'q = p + 15'),
            ('EarlyFrame', 'earlySingle', 'mode = mode & 0xf000', 'mode = mode & 0xe000'),
            ('EarlyFrame', 'earlySingle', 'if mode != 0x8000', 'if mode != 0x4000'),
            ('EarlyFrame', 'earlySingle', 'q = p + 38', 'q = p + 39'),
            ('EarlyFrame', 'earlySingle', 'if links != 1', 'if links != 2'),
            ('EarlyFrame', 'earlySplit_record', 'q = call earlySingle p', 'q = call earlySingle src'),
            ('EarlyFrame', 'earlySplit_record', 'if q == 0 goto bad', 'if q != 0 goto bad'),
        ))

    def test_mount_hint_flows(self):
        self.reject_flows((
            ('MountHints', 'sfPolicy', 'if n != 15', 'if n != 16'),
            ('MountHints', 'sfPolicy', 'if x != 51', 'if x != 52'),
            ('MountHints', 'sfPolicy', 'if x != 100', 'if x != 101'),
            ('MountHints', 'sfPolicy', 'if x != 99', 'if x != 98'),
            ('MountHints', 'sfPolicy', 'return 32', 'return 16'),
            ('BtMap', 'btOpen', 'x = load64 s 180', 'x = load64 s 188'),
            ('BtMap', 'btOpen', 'store64 ctx x 2240', 'store64 ctx x 2232'),
            ('DiskBoot', 'sfCache', 'x = x & 32', 'x = x & 16'),
            ('DiskBoot', 'sfCache', 'x = load64 ctx 2240', 'x = load64 ctx 2232'),
            ('DiskBoot', 'sfCache', 'if x != 3 goto bad', 'if x != 1 goto bad'),
            ('DiskBoot', 'dtProbe', 'call sfCache base ctx', 'call sfCache ctx base'),
            ('DiskBoot', 'dtProbe', 'call sfCache base ctx\nif ok != 1 goto tree',
             'call sfCache base ctx\nif ok == 1 goto tree'),
        ))

    def test_mount_hint_laws(self):
        self.coordinated('MountHints', 'MountHintsPlan', (
            ('sfPolicyExact', ('if x != 0x3276', 'if x != 0x3176'),
             ('chunk read16 0xc 0x3276', 'chunk read16 0xc 0x3176')),
        ))
        self.coordinated('SubvolFields', 'SubvolFieldsPlan', (
            ('siRepeatedChecked', ('if x != 0 goto bad', 'if x == 0 goto bad'),
             ('zero fresh reject\n', 'zero reject fresh\n')),
            ('siSelectedChecked', ('store64 base seen 536', 'store64 base seen 528'),
             ('store base (lit 0x218) mask', 'store base (lit 0x210) mask')),
        ))
        self.coordinated('DiskBoot', 'DiskBootPlan', (
            ('sfCacheVeto', ('if x != 3 goto bad', 'if x == 3 goto bad'),
             ('required pass (ret (lit 0x0))', 'required (ret (lit 0x0)) pass')),
        ))

    def test_selector_laws(self):
        self.coordinated('DiskTree', 'DiskTreePlan', (
            ('dtMismatchChecked', ('if x != owner goto index', 'if x == owner goto index'),
             ('eq asked one visit (eq asked actual visit bad', 'eq asked one visit (eq asked actual bad visit')),
        ))
        self.coordinated('SubvolFields', 'SubvolFieldsPlan', (
            ('siAgreementChecked', ('if a == 1 goto path', 'if a == 2 goto path'),
             ('eq a (lit 0x1) (idOnly b)', 'eq a (lit 0x2) (idOnly b)')),
        ))
        self.coordinated('SubvolNumber', 'SubvolNumberPlan', (
            ('siDecimalStep', ('v = v * 10', 'v = v * 11'),
             ('let value := plus (mul v (lit 0xa)', 'let value := plus (mul v (lit 0xb)')),
        ))
        self.coordinated('EarlyFrame', 'EarlyFramePlan', (
            ('earlySingletonChecked', ('if links != 1', 'if links != 2'),
             ('eq links (lit 0x1) (ret', 'eq links (lit 0x2) (ret')),
        ))

    def reject_flows(self, cases):
        for name, claim, old, new in cases:
            with self.subTest(claim=claim, old=old), tempfile.TemporaryDirectory(dir=self.work) as tmp:
                d = Path(tmp)
                for mod in (*efi.MODULES, 'EfiProfile', *efi.DEPS):
                    shutil.copy(self.k / (mod + '.form'), d)
                path = d / (name + '.form')
                pin = closure(d, name)
                self.assertIn(pin, (d / 'EfiProfile.form').read_text())
                self.assertIn(old, path.read_text())
                path.write_text(path.read_text().replace(old, new, 1))
                profile = d / 'EfiProfile.form'
                profile.write_text(profile.read_text().replace(pin, closure(d, name)))
                arg = f'2:{efi.digest(profile.read_bytes())}:{efi.APPROVAL} ' + ' '.join(efi.MODULES)
                res = subprocess.run([self.root / 'form', '--assembly', '--architecture', arg,
                                      path, 'test.s'], cwd=d, capture_output=True, timeout=60)
                self.assertNotEqual(res.returncode, 0)
                self.assertFalse((d / 'test.s').exists())
                message = ('invalid, cyclic or excessive architecture flow' if claim is None else
                           'ArchFlow_' + claim + ' failed')
                self.assertIn(message.encode(), res.stderr + res.stdout)

    def test_transfer_flows(self):
        self.reject_flows((
            ('NvController', 'nvSetup', 'load8 data 77', 'load8 data 76'),
            ('NvController', 'nvSetup', 'tag = x + 1', 'tag = x + 0'),
            ('NvController', 'nvSetup', 'store64 q tag 40', 'store64 q tag 32'),
            ('NvController', 'diskWindow', 'if x < bytes goto bad', 'if x > bytes goto bad'),
            ('NvGrant', 'nvWidth', 'protocol != 0', 'protocol == 0'),
            ('NvGrant', 'nvWidth', 'load64 slot 40', 'load64 slot 32'),
            ('NvGrant', 'nvWidth', 'tag == 0 goto deny', 'tag == 0 goto wide'),
            ('NvGrant', 'nvWidth', 'tag > 256', 'tag > 257'),
            ('NvGrant', 'nvWidth', 'tag == 1 goto wide', 'tag == 1 goto short'),
            ('NvGrant', 'nvWidth', 'tag < 5', 'tag < 6'),
            ('BtMap', 'btRead', 'size == 4096 goto page', 'size == 4096 goto bad'),
            ('BtMap', 'btRead', 'size != 65536 goto bad', 'size != 65536 goto page'),
            ('BtMap', 'btRead', 'diskWindow ctx phys dst size', 'diskWindow ctx phys dst limit'),
            ('BtMap', 'btRead', 'diskWindow ctx phys dst size\nif ok != 1',
             'diskWindow ctx phys dst size\nif ok == 1'),
            ('BtMap', 'btRead', 'bcVerify ctx off dst size\nif ok != 1',
             'bcVerify ctx off dst size\nif ok == 1'),
        ))

    def test_transfer_laws(self):
        self.coordinated('NvController', 'NvPlan', (
            ('nvCaptured', ('x = load8 data 77', 'x = load8 data 78'),
             ('read8 p (lit 0x4d)', 'read8 p (lit 0x4e)')),
            ('nvCaptured', ('tag = x + 1', 'tag = x + 2'),
             ('(plus mdts one)', '(plus mdts (lit 0x2))')),
            ('nvCaptured', ('store64 q tag 40', 'store64 q tag 32'),
             ('(lit 0x28) (plus mdts one)', '(lit 0x20) (plus mdts one)')),
            ('nvBeforeIssue', ('if x < bytes goto bad', 'if x > bytes goto bad'),
             ('lt grant bytes bad', 'lt bytes grant bad')),
        ))
        self.coordinated('NvGrant', 'NvGrantPlan', (
            ('epvNvGrant', ('tag < 5', 'tag < 4'),
             ('lt tag (lit 0x5) page', 'lt tag (lit 0x4) page')),
            ('epvNvGrant', ('tag == 0 goto deny', 'tag == 0 goto wide'),
             ('eq tag zero veto', 'eq tag zero extent')),
        ))
        self.coordinated('BtMap', 'BtMapFlow', (
            ('btReadGrantChecked', ('if size != 65536 goto bad\n', ''),
             ('(eq size (lit 0x10000) (lt limit size small mapped) bad)',
              '(lt limit size small mapped)')),
        ))

    def test_checksum_pages(self):
        self.reject_flows((
            ('BtPivot', 'bcChild_scan', 'if start > target', 'if start >= target'),
            ('BtPivot', 'bcChild_scan', 'if prev > target', 'if prev >= target'),
            ('BtPivot', 'bcChild_scan', 'store64 slot gen 8', 'store64 slot gen 16'),
            ('BtPivot', 'bcChild_scan', 'store64 slot start 24', 'store64 slot prev 24'),
            ('BtPivot', 'bcChild_scan', 'if gen > generation', 'if gen >= generation'),
            ('BtPivot', 'bcChild_scan', 'gen = load64 p 25', 'gen = load64 p 17'),
            ('BtPage', 'bcLeaf', 'floor = count * 25', 'floor = count * 24'),
            ('BtPage', 'bcLeaf_scan', 'if off < floor', 'if off <= floor'),
            ('BtPage', 'bcLeaf_scan', 'if x != edge', 'if x == edge'),
            ('BtPage', 'bcLeaf', 'edge = 16283', 'edge = 16282'),
            ('BtPage', 'bcLeaf_scan', 'payload = base + off', 'payload = base + n'),
            ('BtWarm', 'bcPrime', 'if x == 0 goto eager', 'if x != 0 goto eager'),
            ('BtWarm', 'bcPrime', 'x = n >> 2', 'x = n >> 3'),
            ('BtWarm', 'bcPrime', 'if x > 65536 goto page', 'if x >= 65536 goto page'),
            ('BtWarm', 'bcPrime', 'store64 ctx 1 2208', 'store64 ctx 0 2208'),
            ('BtSeek', 'bcDive_visit', 'fuel = load64 ctx 2232', 'fuel = load64 ctx 2224'),
            ('BtSeek', 'bcDive_visit', 'fuel = fuel - 1', 'fuel = fuel - 0'),
            ('BtSeek', 'bcDive_visit', 'store64 ctx fuel 2232', 'store64 ctx level 2232'),
            ('BtSeek', 'bcDive_visit', 'btNode ctx addr gen level 7', 'btNode ctx addr target level 7'),
            ('BtSeek', 'bcDive_visit', 'gen = load64 slot 8', 'gen = load64 slot 16'),
            ('BtSeek', 'bcDive_visit', 'bcChild node target lo hi gen slot', 'bcChild node target lo hi level slot'),
            ('BtSeek', 'bcFetch', 'saved = ctx + 0x8700000', 'saved = ctx + 0x8700008'),
            ('BtSeek', 'bcFetch', 'bfCopy saved node 16384', 'bfCopy saved node 16383'),
            ('BtSeek', 'bcFetch', 'bfCopy node saved 16384', 'bfCopy node saved 16383'),
            ('BtSeek', 'bcFetch', 'store64 ctx 65537 2192', 'store64 ctx 0 2192'),
            ('BtServe', 'bcVerify', 'if bytes < 4096', 'if bytes <= 4096'),
            ('BtServe', 'bcVerify', 'if bytes > 65536', 'if bytes >= 65536'),
            ('BtServe', 'bcVerify', 'x = logical & 4095', 'x = logical & 4094'),
            ('BtServe', 'bcVerify', 'if x < logical', 'if x > logical'),
            ('BtServe', 'bcVerify', 'if x < ptr', 'if x > ptr'),
            ('BtServe', 'bcVerify_sector', 'if logical < x goto miss', 'if logical <= x goto miss'),
            ('BtServe', 'bcVerify_sector', 'if logical < x goto check', 'if logical <= x goto check'),
            ('BtServe', 'bcVerify_sector', 'bcFetch ctx logical', 'bcFetch ctx ptr'),
            ('BtServe', 'bcVerify_sector', 'btVerify ctx logical ptr 4096', 'btVerify ctx logical ptr bytes'),
            ('BtServe', 'bcVerify_sector', 'ptr = ptr + 4096', 'ptr = ptr + 4095'),
            ('BtFile', 'bfChecks', 'store64 ctx 0 2208', 'store64 ctx 1 2208'),
            ('BtFile', 'bfChecks', 'store64 ctx 0 2232', 'store64 ctx 1 2232'),
            ('BtFile', 'bfWalk_visit', 'if owner != 7 goto next', 'if owner == 7 goto next'),
            ('BtFile', 'bfWalk_visit', 'store64 ctx fuel 2232', 'store64 ctx level 2232'),
        ))

    def test_checksum_page_laws(self):
        self.coordinated('BtSeek', 'BtSeekPlan', (
            ('bcRestoreChecked',
             ('bfCopy node saved 16384',
              'bfCopy saved node 16384'),
             ('copy dest src n (fun', 'copy src dest n (fun')),
        ))
        self.coordinated('BtWarm', 'BtWarmPlan', (
            ('bcAdmitChecked',
             ('if x != 1 goto bad',
              'if x == 1 goto bad'),
             ('  eq valid success publish refuse', '  eq valid success refuse publish')),
        ))
        self.coordinated('BtServe', 'BtServePlan', (
            ('bcAbortChecked',
             ('if x != 1 goto bad\ncheck:\nx = call btVerify ctx logical ptr 4096\nif x != 1 goto bad',
              'if x == 1 goto bad\ncheck:\nx = call btVerify ctx logical ptr 4096\nif x == 1 goto bad'),
             ('  eq valid success step reject', '  eq valid success reject step')),
        ))
        self.coordinated('BtPivot', 'BtPivotPlan', (
            ('pivotEndChecked',
             ('0xffffffffffffbfff',
              '0xffffffffffffbffe'),
             ('0xffffffffffffbfff', '0xffffffffffffbffe')),
        ))

    def test_physical_width(self):
        self.reject_flows((
            ('EfiVideo', 'efiVideo', 'call efiPanel base mode', 'call efiPanel base gop'),
            ('EfiVideo', 'efiPanel', 'call efiPhysical base bar bytes', 'call efiPhysical base bar pitch'),
            ('EfiVideo', 'efiPanel', 'bar bytes\nif x != 1', 'bar bytes\nif x == 1'),
            ('EfiVideo', 'efiPanel', 'x = call efiPhysical', 'store64 base bar 88\nx = call efiPhysical'),
            ('EfiVideo', 'efiPhysical', 'bits = load64 base 240', 'bits = load64 base 232'),
            ('EfiVideo', 'efiPhysical', 'bits < 36', 'bits < 35'),
            ('EfiVideo', 'efiPhysical', 'bits > 52', 'bits > 53'),
            ('EfiVideo', 'efiPhysical', 'bytes == 0', 'bytes == 1'),
            ('EfiVideo', 'efiPhysical', 'stop = bar + bytes', 'stop = bar + bits'),
            ('EfiVideo', 'efiPhysical', 'stop < bar', 'stop < bits'),
            ('EfiVideo', 'efiPhysical', 'stop > 0x10000000000', 'stop > 0x10000001000'),
            ('EfiVideo', 'efiPhysical', '1 << bits', '2 << bits'),
            ('EfiVideo', 'efiPhysical', 'stop > limit', 'stop >= limit'),
            ('EfiLoad', 'efiLoad', 'ptr = load32 work EfiWork_version', 'ptr = load32 work 36'),
            ('EfiLoad', 'efiLoad', 'ptr = load32 work EfiWork_version', 'ptr = load64 work 40'),
            ('EfiLoad', 'efiLoad', 'store64 base ptr 240', 'store64 base ptr 232'),
        ))

    def test_embedded_transport(self):
        self.reject_flows((
            ('EfiLoad', 'efiLoad', 'call efiCarrier ptr len extent', 'call efiCarrier 1 len extent'),
            ('EfiLoad', 'efiLoad', 'if mode != 2 goto external', 'if mode == 2 goto external'),
            ('EfiLoad', 'efiLoad', 'store32 work mode 44', 'store32 work mode 40'),
            ('EfiLoad', 'efiEnd', 'if status == 2 goto embedded', 'if status == 1 goto embedded'),
            # Removing the sole edge into the AP startup block is refused
            # before the flow checker, as an unreachable block.
            ('EfiLoad', None, 'if status == 2 goto embedded', 'if status == 2 goto stop'),
            ('EfiStation', 'efiInside', 'if last < stop', 'if last <= stop'),
            ('EfiStation', 'efiInside', 'v = load8 base 1024', 'v = load8 base 1025'),
            ('EfiStation', 'efiSilent', '0x909001b0909003b0', '0x909001b0e9e603b0'),
            ('EfiStation', 'efiDesk', 'store64 base 0 232', 'store64 base 0 224'),
            ('EfiStation', 'efiDesk', 'rootMatch ctx src n digest', 'rootMatch ctx src 0 digest'),
            ('EfiStation', 'efiDesk', 'rootMatch ctx dst want digest', 'rootMatch ctx dst n digest'),
            ('EfiStation', 'efiDesk', 'store32 base limit 68', 'store32 base limit 64'),
            ('EfiStation', 'efiFresh', 'left = 0x100000', 'left = 0x80000'),
            ('EfiStation', 'efiFresh_zero', 'store64 p 0', 'store64 p 1'),
            ('EfiStation', 'efiInflate', 'if n < 48', 'if n < 47'),
            ('EfiStation', 'efiInflate', '0x313050435a4d5246', '0x313050435a4d5247'),
            ('EfiStation', 'efiInflate_frame', 'if left < 4', 'if left < 3'),
            ('EfiStation', 'efiInflate_frame', 'if size > left', 'if size >= left'),
            ('EfiStation', 'efiInflate_decode', 'zFrame ctx p size dst take', 'zFrame ctx p left dst take'),
            ('EfiStation', 'efiInflate_decode', 'left = left - size', 'left = left - take'),
            ('EfiConsent', 'efiTrial', '0x9ffff', '0x10ffff'),
            ('EfiConsent', 'efiTrial', 'store32 scratch 2 44', 'store32 scratch 1 44'),
            ('EfiConsent', 'efiTrial', 'if result != 1 goto bad', 'if result != 0 goto bad'),
            ('EfiConsent', 'efiResult', 'if result != 1 goto failed', 'if result == 1 goto failed'),
            ('EfiConsent', 'efiConsent', 'if x == 84 goto test', 'if x == 84 goto ask'),
            ('EfiConsent', 'efiWaitKey_poll', 'polls = polls - 1', 'polls = polls - 0'),
            ('EfiConsent', 'efiWaitKey_poll', 'if x != 0 goto bad', 'if x == 0 goto bad'),
            ('EfiConsent', 'efiConsent', 'if x != 13 goto bad', 'if x != 27 goto bad'),
            ('EfiConsent', 'efiConsent', 'clear = load64 cout 48', 'clear = load64 cout 40'),
            ('EfiLoad', 'efiLoad', 'reason = EfiAborted', 'reason = EfiNoRoom'),
        ))

    def test_coordinated_embedded(self):
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiGuardKeys', ('if status == 2 goto embedded', 'if status == 1 goto embedded'),
             ('eq mode (lit 0x2) cpu', 'eq mode (lit 0x1) cpu')),
        ))
        self.coordinated('EfiStation', 'EfiStationPlan', (
            ('efiCarrierChecked', ('if tcg != 1 goto bad', 'if tcg != 0 goto bad'),
             ('eq tcg (lit 0x1)', 'eq tcg (lit 0x0)')),
            ('efiInflateBound', ('if want > 0x1ffff000', 'if want > 0x20000000'),
             ('lt (lit 0x1ffff000) want bad', 'lt (lit 0x20000000) want bad')),
            ('efiFrameBound', ('if left != 0 goto bad', 'if left != 1 goto bad'),
             ('eq left z (ret want) bad', 'eq left (lit 0x1) (ret want) bad')),
            ('efiFrameBound', ('if remain < 0x2000000', 'if remain < 0x2100000'),
             ('lt remain cap (start remain)', 'lt remain (lit 0x2100000) (start remain)')),
            ('efiAdvance', ('dst = dst + take', 'dst = dst + size'),
             ('let again := frame ctx (plus p size) (sat left size) (plus dst take)',
              'let again := frame ctx (plus p size) (sat left size) (plus dst size)')),
            ('efiDetachedChecked', ('store32 base limit 68', 'store32 base limit 64'),
             ('write32 base (lit 0x44) (plus dst want)', 'write32 base (lit 0x40) (plus dst want)')),
            ('efiDetachedChecked', ('digest = src + 16', 'digest = src + 8'),
             ('(plus src (lit 0x10)) (pass newc)', '(plus src (lit 0x8)) (pass newc)')),
            ('efiDetachedChecked', ('store64 base 0 216', 'store64 base 0 208'),
             ('clear 0xd8', 'clear 0xd0')),
            ('efiDetachedChecked', ('rootMatch ctx 0x100000 0x300000 digest',
                                    'rootMatch ctx 0x100000 0x200000 digest'),
             ('0x300000) (plus base (lit 0xa8)) (pass', '0x200000) (plus base (lit 0xa8)) (pass')),
        ))
        self.coordinated('EfiConsent', 'EfiConsentPlan', (
            ('efiTrialRelease', ('efiInvoke free vector 1', 'efiInvoke free slot 1'),
             ('invoke free addr one z z z', 'invoke free slot one z z z')),
            ('efiTrialRelease', ('store32 scratch 2 44', 'store32 scratch 1 44'),
             ('write32 work (lit 0x2c) (lit 0x2)', 'write32 work (lit 0x2c) (lit 0x1)')),
            ('efiConfirmChecked', ('if x == 84 goto test', 'if x == 84 goto ask'),
             ('eq c (lit 0x54) probe', 'eq c (lit 0x54) confirm')),
            ('efiConfirmChecked', ('if x != 13 goto bad', 'if x != 27 goto bad'),
             ('eq c (lit 0xd)', 'eq c (lit 0x1b)')),
            ('efiConfirmChecked', ('clear = load64 cout 48', 'clear = load64 cout 40'),
             ('read64 output (lit 0x30)', 'read64 output (lit 0x28)')),
        ))

    def test_coordinated_width(self):
        self.coordinated('EfiVideo', 'EfiVideoPlan', (
            ('physicalChecked', ('1 << bits', '2 << bits'),
             ('cpu := lt (shl (lit 0x1)', 'cpu := lt (shl (lit 0x2)')),
        ))
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiWindowAdmission', ('store64 base ptr 240', 'store64 base ptr 232'),
             ('write64 base (lit 0xf0) bits', 'write64 base (lit 0xe8) bits')),
        ))

    def test_approval(self):
        # A coordinated implementation, plan AND proof change can satisfy
        # the local rule. It must not renew its own boot authorization.
        with tempfile.TemporaryDirectory(dir=self.work) as tmp:
            d = Path(tmp)
            for mod in (*efi.MODULES, *efi.DEPS, 'EfiProfile'):
                shutil.copy(self.k / (mod + '.form'), d)
            profile = d / 'EfiProfile.form'
            src, plan = d / 'DiskTop.form', d / 'DiskTopPlan.form'
            saved = {path: path.read_bytes() for path in (profile, src, plan)}
            old = closure(d, 'DiskTop')
            self.assertEqual(src.read_text().count('if 12 < left'), 1)
            self.assertEqual(plan.read_text().count('lt (lit 0xc)'), 4)
            src.write_text(src.read_text().replace('if 12 < left', 'if 13 < left'))
            plan.write_text(plan.read_text().replace('lt (lit 0xc)', 'lt (lit 0xd)'))
            profile.write_text(profile.read_text().replace(old, closure(d, 'DiskTop')))
            arg = f'2:{efi.digest(profile.read_bytes())}:{efi.APPROVAL} ' + ' '.join(efi.MODULES)
            output = d / 'held.s'
            output.write_bytes(b'previous output')
            result = subprocess.run([self.root / 'form', '--assembly', '--architecture', arg,
                                     src, output], cwd=d, capture_output=True, timeout=120)
            self.assertGreater(result.returncode, 0)
            self.assertIn(b'architecture contract differs; computed SHA256:', result.stderr + result.stdout)
            self.assertEqual(output.read_bytes(), b'previous output')
            # Only in this disposable fixture, prove the changed policy is
            # internally consistent. Check only: never use it to emit code.
            profile.write_text(profile.read_text().removesuffix(f'contract {efi.APPROVAL}\n'))
            local = guest_build.run(d, self.root / 'form', '--check', src)
            self.assertIn(b'checked ArchLaw_epvDiskTop by term', local.splitlines())
            for path, data in saved.items():
                path.write_bytes(data)
            arg = f'2:{efi.PROFILE}:{efi.APPROVAL} ' + ' '.join(efi.MODULES)
            guest_build.run(d, self.root / 'form', '--assembly', '--architecture', arg, src, output)
            self.assertEqual(output.read_bytes(), (self.work / 'checked/DiskTop.s').read_bytes())

    def test_coordinated_stale_window(self):
        # The changed source and plan agree. Repin their closure so that
        # only the independent admission or copy obligation can catch it.
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiWindowCopies', ('EfiImageBytes 0x300000', 'EfiImageBytes 0x200000'),
             ('imageBytes := lit 0x300000', 'imageBytes := lit 0x200000')),
            ('efiWindowAdmission', ('EfiImagePages 768', 'EfiImagePages 512'),
             ('lowPages := lit 0x300', 'lowPages := lit 0x200')),
            ('efiWindowCopies', ('efiCopy table src 72', 'efiCopy table src 32'),
             ('imageBytes) (lit 0x48)', 'imageBytes) (lit 0x20)')),
            ('efiWindowAdmission', ('store64 base status 200', 'store64 base status 160'),
             ('write64 base (lit 0xc8) source', 'write64 base (lit 0xa0) source')),
            ('efiWindowAdmission', ('if ok != 1 goto release', 'if ok != 2 goto release'),
             ('eq valid one (eq mode', 'eq valid two (eq mode')),
        ))
        self.coordinated('EfiStation', 'EfiStationPlan', (
            ('efiCarrierChecked', ('extent != 0x300058', 'extent != 0x200058'),
             ('eq extent header external', 'eq extent (lit 0x200058) external')),
            ('efiCarrierChecked', ('extent != 0x300058', 'extent != 0x300030'),
             ('eq extent header external', 'eq extent (lit 0x300030) external')),
        ))

    def test_coordinated_map(self):
        self.coordinated('EfiMap', 'EfiMapPlan', (
            ('efiMapBands', ('limit 256 1024 ok', 'limit 256 768 ok'),
             ('\n  cover marks first limit (lit 0x100) (lit 0x400)',
              '\n  cover marks first limit (lit 0x100) (lit 0x300)')),
            ('efiMapBands', ('marks = marks + 768', 'marks = marks + 512'),
             ('plus marks low', 'plus marks (lit 0x200)')),
            ('efiMapBands', ('low > 768', 'low > 512'),
             ('lt low x bad', 'lt (lit 0x200) x bad')),
            ('efiZeroCount', ('left = 262912', 'left = 262656'),
             ('jump marks (lit 0x40300)', 'jump marks (lit 0x40200)')),
            ('efiZeroCount', ('need = 262912', 'need = 262656'),
             ('marks high (lit 0x40300)', 'marks high (lit 0x40200)')),
            ('mapLeafChecked', ('edge = start + 512', 'edge = start + 4'),
             ('lt start limit (lt first (plus start (lit 0x200)) gate', 'lt start limit (lt first (plus start (lit 0x4)) gate')),
            ('efiBalance', ('if need != 0 goto bad', 'if need != 1 goto bad'),
             ('let complete := eq need z', 'let complete := eq need (lit 0x1)')),
        ))
        self.coordinated('EfiCover', 'EfiCoverPlan', (
            ('efiCoverGuard', ('if v != 0 goto bad', 'if v != 1 goto bad'),
             ('read8 ptr z (fun (v : V) => eq v z', 'read8 ptr z (fun (v : V) => eq v one')),
        ))

    def test_unique_boot_disk(self):
        # Even coordinated and re-pinned changes may neither forget an
        # exemption nor erase the newly selected boot medium.
        self.coordinated('FwDisk', 'FwDiskPlan', (
            ('fwUniqueChecked', ('side = 1', 'side = 0'),
             ('(next chosen one) bad;', '(next chosen z) bad;')),
            ('fwUniqueChecked', ('chosen = p', 'chosen = 0'),
             ('eq chosen z (next p side) bad;', 'eq chosen z (next z side) bad;')),
        ))

    def test_board_snapshot(self):
        self.reject_flows((
            ('EfiLoad', 'efiSnapshot', 'call fwBoard systemTable buffer n stride',
             'call fwBoard work buffer n stride'),
            ('EfiLoad', 'efiSnapshot', 'call fwBoard systemTable buffer n stride',
             'call fwBoard systemTable buffer stride n'),
            ('EfiLoad', 'efiSnapshot', 'if x != 1 goto unsupported', 'if x == 1 goto unsupported'),
            ('EfiLoad', 'efiEnd', 'if ok != 1 goto unsupported', 'if ok == 1 goto unsupported'),
            ('EfiLoad', 'efiEnd', 'if ok != 1 goto stop', 'if ok == 1 goto stop'),
            ('EfiLoad', 'efiEnd', 'if ok != 1 goto stop', 'if ok != 1 goto unsupported'),
            ('EfiLoad', 'efiEnd', 'if status != EfiBad goto stop\nok = call efiScan get work buffer systemTable',
             'if status != EfiBad goto stop\nok = 1'),
            ('EfiLoad', 'efiEnd', 'if ok != 1 goto stop\nkey = load64 work EfiWork_key',
             'if ok != 1 goto stop\nkey = load64 work EfiWork_bytes'),
            ('EfiLoad', 'efiLoad', '0x5453595320494249 EfiSystem_size', '0x5453595320494249 104'),
            ('EfiLoad', 'efiLoad', 'if ok != 2 goto release', 'if ok == 2 goto release'),
            ('EfiLoad', 'efiLoad', 'reason = EfiUnsupported', 'reason = EfiNoRoom'),
        ))
        # Keep the code and lowering in agreement. Only the independent
        # constraints on the board walk and the two exit attempts remain.
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiBoardBound', ('call fwBoard systemTable buffer n stride',
                               'call fwBoard systemTable buffer stride n'),
             ('board system buffer n stride (fun', 'board system buffer stride n (fun')),
            ('efiBoardBound', ('if x != 1 goto unsupported', 'if x != 2 goto unsupported'),
             ('eq ok one (ret one) (ret (lit 0x2))', 'eq ok (lit 0x2) (ret one) (ret (lit 0x2))')),
            ('efiGuardKeys', ('if ok != 1 goto unsupported', 'if ok != 2 goto unsupported'),
             ('allow ready (ret (lit 0x2)) first', 'eq ready (lit 0x2) first (ret (lit 0x2))')),
            ('efiGuardKeys', ('if ok != 1 goto stop', 'if ok != 1 goto unsupported'),
             ('allow ready late\n', 'allow ready (ret (lit 0x2))\n')),
        ))

    def test_board_flows(self):
        self.reject_flows((
            ('Board', 'fwSize', 'if n < 36', 'if n < 35'),
            ('Board', 'fwSize', 'call fwSum p n', 'call fwSum p 36'),
            ('Board', 'fwSelect_scan', 'if found != 0', 'if found == 0'),
            ('Board', 'fwSeparate', 'if v <= b', 'if v < b'),
            ('Board', 'fwDevices', 'fwSeparate root n irq isize', 'fwSeparate root n irq fsize'),
            ('Board', 'fwBoard', 'if n < 52', 'if n < 44'),
            ('Board', 'fwBoard', 'if n > 2084', 'if n > 2092'),
            ('Board', 'fwBoard', 'v = v & 7', 'v = v & 3'),
            ('BoardRange', 'fwSpan', 'if ptr < 4096', 'if ptr < 4095'),
            ('BoardRange', 'fwSpan', 'if len > 65536', 'if len > 65537'),
            ('BoardRange', 'fwSpan_scan', 'if seen != 0', 'if seen == 0'),
            ('BoardRange', 'fwSpan_scan', 'if kind == 6', 'if kind == 7'),
            ('BoardRoot', 'fwSum_loop', 'acc = acc & 255', 'acc = acc & 127'),
            ('BoardRoot', 'fwFind_scan', 'if ptr != 0', 'if ptr == 0'),
            ('BoardRoot', 'fwChecks', 'fwSum ptr 36', 'fwSum ptr 20'),
            ('BoardRoot', 'fwRsdp', 'if x != 36', 'if x != 35'),
            ('BoardRoot', 'fwRoot', 'if n >= 257', 'if n >= 258'),
            ('BoardPorts', 'fwFixed', 'if len < 116', 'if len < 115'),
            ('BoardPorts', 'fwFixed', 'v & 65504', 'v & 65472'),  # allow CMOS absent
            ('BoardPorts', 'fwFixed', 'mask = v & 2', 'mask = v & 1'),
            ('BoardPorts', 'fwIrq', 'if len < 44', 'if len < 43'),
            ('BoardPorts', 'fwIrq_scan', 'if left < size', 'if left <= size'),
            ('BoardPorts', 'fwIrq_scan', 'if size != 16', 'if size != 12'),
            ('BoardPorts', 'fwIrq_scan', 'if size != 8', 'if size != 7'),
            ('BoardPorts', 'fwIrq_scan', 'v = v & 1', 'v = v & 2'),
        ))

    def test_board_laws(self):
        self.coordinated('Board', 'BoardPlan', (
            ('fwPair', ('fwSeparate fixed fsize irq isize', 'fwSeparate fixed fsize irq fsize'),
             ('apart f m i k', 'apart f m i m')),
        ))
        self.coordinated('BoardRange', 'BoardRangePlan', (
            ('fwOwner', ('if seen != 0', 'if seen != 1'), ('eq seen z', 'eq seen (lit 0x1)')),
        ))
        self.coordinated('BoardRoot', 'BoardRootPlan', (
            ('fwChecksumVeto', ('fwSum ptr 20', 'fwSum ptr 19'),
             ('sum ptr (lit 0x14) (fun (a : V) => eq a (lit 0x1) full',
              'sum ptr (lit 0x13) (fun (a : V) => eq a (lit 0x1) full')),
        ))
        self.coordinated('BoardPorts', 'BoardPortsPlan', (
            ('portsKeyboard', ('mask = v & 2', 'mask = v & 1'),
             ('band arch (lit 0x2)', 'band arch (lit 0x1)')),
            ('portsKeyboard', ('v & 65504', 'v & 65472'),
             ('band arch (lit 0xffe0)', 'band arch (lit 0xffc0)')),
            ('portsDual', ('if v != 1 goto bad', 'if v != 0 goto bad'),
             ('eq flags (lit 0x1) start', 'eq flags (lit 0x0) start')),
        ))

    def test_projection_options(self):
        self.reject_flows((
            ('HomeOption', 'dmPrefix', 'n < 19', 'n < 18'),
            ('HomeOption', 'dmTarget', 'n != 90', 'n < 90'),
            ('HomeOption', 'dmTarget', 'n != 92', 'n < 92'),
            ('HomeOption', 'dmTarget', '0x2c6f723a73667274', '0x2c77723a73667274'),
            ('HomeOption', 'dmTag', 'btUuid dst ctx', 'btUuid dst dst'),
            ('HomeOption', 'dmOptions', 'seen = 0', 'seen = 1'),
            ('HomeOption', 'dmOptions_loop', 'seen & tag', 'seen & 0'),
        ))

    def test_projection_paths(self):
        self.reject_flows((
            ('HomePath', 'dmMove', 'local src dst x', 'local src dst x\nn = n - 1'),
            ('HomePath', 'dmMove_loop', 'n = n - 1', 'n = n + 1'),
            ('HomePath', 'dmPoint', 'edge == 47', 'edge == 46'),
            ('HomePath', 'dmPoint', 'store64 h seen 136', 'store64 h bit 136'),
            ('HomePath', 'dmRoot', 'dmPoint h row 2', 'dmPoint h row 1'),
            ('HomePath', 'dmPath', 'n > 4089', 'n > 4090'),
            ('HomePath', 'dmPath', 'n > 4086', 'n > 4087'),
            ('HomePath', 'dmPath', 'mask & zone', 'mask | zone'),
        ))

    def test_projection_pack(self):
        self.reject_flows((
            ('DiskPack', 'dtPack', 'n > 8192', 'n > 8193'),
            ('DiskPack', 'dtPack', 'off = start', 'off = 0'),
            ('DiskPack', 'dtPack_loop', 'ord = prior + i', 'ord = i'),
            ('DiskPack', 'dtPack_loop', 'dmPath h row', 'dmPath h h'),
            ('DiskPack', 'dtPack_loop', 'dtHeader p ord', 'dtHeader p i'),
            ('DiskPack', 'dtPack_loop', 'store64 h n 104', 'store64 h count 104'),
            ('DiskPack', 'dtPack_loop', 'store64 h off 112', 'store64 h total 112'),
        ))

    def test_projection_walks(self):
        self.reject_flows((
            ('DiskTree', 'dtRootMeta', 'dmRemember h row addr gen', 'dmRemember h row addr id'),
            ('DiskTree', 'dtTree', 'dmOptions base ctx h', 'dmOptions ctx ctx h'),
            ('DiskTree', 'dtTree', 'store64 h x 128', 'store64 h 0 128'),
            ('DiskTree', 'dtTree', 'dmForest ctx h out len x', 'dmForest ctx h out len len'),
            ('HomeView', 'dmZone', 'x != 101', 'x != 102'),
            ('HomeView', 'dmRemember', 'store64 slot gen 16', 'store64 slot addr 16'),
            ('HomeView', 'dmSelect', 'x != zone', 'x != x'),
            ('HomeView', 'dmClear', 'left = 1024', 'left = 1023'),
            ('HomeView', 'dmClear_again', 'p = p + 8', 'p = p + 16'),
            ('HomeView', 'dmAppend', 'bfWalk ctx owner', 'bfWalk ctx zone'),
            ('HomeView', 'dmAppend', '56\nx = call bfWalk ctx owner addr gen',
             '56\nx = call bfWalk ctx owner addr owner'),
            ('HomeView', 'dmAppend', 'dtComplete h s\nif x != 1', 'dtComplete h s\nif x != 0'),
            ('HomeView', 'dmAppend', 'dtOrder h\nif x != 1', 'dtOrder h\nif x != 0'),
            ('HomeView', 'dmForest', 'x != mask', 'x != x'),
            ('HomeView', 'dmForest', 'cap size 1\nif size == 0', 'cap size 1\nif size == 1'),
        ))

    def test_projection_laws(self):
        # Keep body and flow in agreement, without changing the independent law.
        self.coordinated('HomeOption', 'HomeOptionPlan', (
            ('dmHomeRO', ('0x2c6f723a73667274', '0x2c77723a73667274'),
             (':= 0x2c6f723a73667274', ':= 0x2c77723a73667274')),
            ('dmLogRO', ('0x6f766275732c6f72', '0x6f766275732c7772'),
             (':= 0x6f766275732c6f72', ':= 0x6f766275732c7772')),
            ('dmRejectOverlap', ('if n != 0 goto bad', 'if n == 0 goto bad'),
             ('  eq overlap zero next bad\n', '  eq overlap zero bad next\n')),
        ))
        self.coordinated('HomePath', 'HomePathLaw', (
            ('dmRoomLaw', ('n > 4089', 'n > 4090'),
             ('isHome (lt (lit 0xff9)', 'isHome (lt (lit 0xffa)')),
        ))
        self.coordinated('HomeView', 'HomeViewPlan', (
            ('dmRequiredChecked', ('dmAppend ctx h dst cap size 1', 'dmAppend ctx h dst cap size 2'),
             ('let home := append size (lit 0x1)', 'let home := append size (lit 0x2)')),
            ('dmFullChecked', ('x != 31', 'x != 15'),
             ('eq state (lit 0x1f) (name', 'eq state (lit 0xf) (name')),
        ))
        self.coordinated('DiskPack', 'DiskPackPlan', (
            ('dtCommitChecked', ('store64 h off 112', 'store64 h total 112'),
             ('0x70) off (ret total))\n', '0x70) total (ret total))\n')),
        ))

    def test_alias_flows(self):
        self.reject_flows((
            ('DiskNode', 'dtNode', 'links == 0', 'links == 1'),
            ('DiskNode', 'dtNode', 'links > 128', 'links > 129'),
            ('DiskNode', 'dtNode', 'links != 1', 'links > 2'),
            ('DiskNode', 'dtNode', 'root:\nif links != 1', 'root:\nif links > 2'),
            ('DiskNode', 'dtNode', '8192 - links', '8192 - 1'),
            ('DiskNode', 'dtReserve', 'used + size', 'used + used'),
            ('DiskNode', 'dtReserve', 'store64 h row 32', 'store64 h dst 32'),
            ('DiskNode', 'dtNode', 'store64 row 0 104', 'store64 row id 104'),
            ('DiskNode', 'dtNode_aliases', 'copy + 6144', 'copy + 4096'),
            ('DiskNode', 'dtNode_aliases', 'copy row 88', 'copy copy 88'),
            ('DiskNode', 'dtNode_aliases', 'copy mode 32', 'copy id 32'),
            ('DiskNode', 'dtNode_aliases', 'copy size 40', 'copy links 40'),
            ('DiskNode', 'dtNode_aliases', 'copy dst 48', 'copy row 48'),
            ('DiskNames', 'dtFind_scan', 'x < id goto right', 'x <= id goto right'),
            ('DiskNames', 'dtRef', 'owner = load64 h 32', 'owner = load64 h 24'),
            ('DiskNames', 'dtRef_scan', 'p = p + size', 'p = p + len'),
            ('DiskNames', 'dtRef_scan', 'store64 row parent 8', 'store64 row idx 8'),
            ('DiskNames', 'dtRef_scan', 'store64 owner seen 96', 'store64 row seen 96'),
            ('DiskNames', 'dtMatch_scan', 'x != parent goto next', 'x == parent goto next'),
            ('DiskNames', 'dtMatch_scan', 'dtEqual name dst len', 'dtEqual name name len'),
            ('DiskNames', 'dtPeer', 'dtMatch row count y', 'dtMatch row count id'),
            ('DiskNames', 'dtPeer', 'flags != 1', 'flags != 3'),
            ('DiskNames', 'dtPeer', 'flags != 3', 'flags != 1'),
            ('DiskPack', 'dtRecord', 'k != 0x8000', 'k != 0x4000'),
            ('DiskPack', 'dtRecord', 'store64 owner ino 104', 'store64 owner mode 104'),
            ('DiskPack', 'dtRecord', 'ino = first', 'ino = row'),
            ('DiskPack', 'dtRecord', 'first >= ino', 'first > ino'),
        ))

    def test_alias_certificates(self):
        # Change both descriptions together, leaving each independent law intact.
        self.coordinated('DiskNode', 'DiskNodePlan', (
            ('dtCoverageChecked', ('seen != x', 'seen != seen'),
             ('  eq seen links finish fail', '  eq seen seen finish fail')),
        ))
        self.coordinated('DiskNames', 'DiskNamesPlan', (
            ('dtReserveChecked', ('seen >= count', 'seen > count'),
             (':= lt seen count commit reject', ':= lt count seen reject commit')),
        ))
        self.coordinated('DiskPack', 'DiskPackPlan', (
            ('dtOrdinalChecked', ('n = 0\ngoto emit', 'n = n\ngoto emit'),
             ('lt first ino (emit first (lit 0x0)) bad)\n', 'lt first ino (emit first n) bad)\n')),
        ))

    def test_group_modes(self):
        self.reject_flows([
            ('DiskNames', 'dtRights', '0x81b0 goto plain', '0x81b0 goto runnable'),
            ('DiskNames', 'dtRights', '0x81b4 goto plain', '0x81b6 goto plain'),
            ('DiskNames', 'dtRights', '0x41f8 goto dir', '0x41f8 goto plain'),
            ('DiskNames', 'dtRights', '0x41fd goto dir', '0x41ff goto dir'),
        ])
        # A matching source and plan must not turn group data into an executable
        # or extend group directory access to a world-writable directory.
        self.coordinated('DiskNames', 'DiskRightsPlan', (
            ('diskRightsChecked', ('0x81b0 goto plain', '0x81b0 goto runnable'),
             ('(lit 0x81b0) plain', '(lit 0x81b0) exec')),
            ('diskRightsChecked', ('0x41fd goto dir', '0x41ff goto dir'),
             ('(lit 0x41fd) dir', '(lit 0x41ff) dir')),
        ))

    def test_rights_certificate(self):
        # Source and plan both misclassify 0755 as non-executable.
        self.coordinated('DiskNames', 'DiskRightsPlan', (
            ('diskRightsChecked', ('0x81ed goto runnable', '0x81ed goto plain'),
             ('(lit 0x81ed) exec folders', '(lit 0x81ed) plain folders')),
        ))

    def test_mirror_certificates(self):
        # Both descriptions silently discard C when all three are valid.
        self.coordinated('BtMap', 'BtBallot', (
            ('btPolicyChecked', ('return 3', 'return 1'), ('lit 0x3', 'lit 0x1')),
        ))
        self.coordinated('DiskTree', 'DiskLayout', (
            ('diskLayoutChecked', None, ('dlFirstRow : W64 := 0x30000', 'dlFirstRow : W64 := 0x31000')),
        ))

    def test_catalog_certificates(self):
        self.coordinated('BtCatalog', 'BtIndexPlan', (
            ('bxSealChecked', ('8192 < used', '8193 < used'),
             ('lt (lit 0x2000) n deny', 'lt (lit 0x2001) n deny')),
        ))
        self.coordinated('DiskTree', 'DiskBounds', (
            ('dlChunkSaved', None, ('dlChunkSaved : DlAdd 0x83a1000 0x3f8d',
                                    'dlChunkSaved : DlAdd 0x83a1000 0x3f8e')),
        ))

    def coordinated(self, module, model, cases):
        for law, body, plan in cases:
            with self.subTest(law=law), tempfile.TemporaryDirectory(dir=self.work) as tmp:
                d = Path(tmp)
                for mod in (*efi.MODULES, *efi.DEPS, 'EfiProfile'):
                    shutil.copy(self.k / (mod + '.form'), d)
                profile = d / 'EfiProfile.form'
                pins = {mod: closure(d, mod) for mod in efi.MODULES}
                for mod, edit in [(module, body), (model, plan)]:
                    if edit is None:
                        continue
                    before, after = edit
                    source = d / (mod + '.form')
                    code = source.read_text()
                    self.assertEqual(code.count(before), 1)
                    source.write_text(code.replace(before, after))
                # Shared certificates such as DiskLayout affect multiple closures.
                text = profile.read_text()
                for mod, pin in pins.items():
                    current = closure(d, mod)
                    if current != pin:
                        self.assertIn(pin, text)
                        text = text.replace(pin, current)
                self.assertNotEqual(pins[module], closure(d, module))
                profile.write_text(text)
                arg = f'2:{efi.digest(profile.read_bytes())}:{efi.APPROVAL} ' + ' '.join(efi.MODULES)
                res = subprocess.run([self.root / 'form', '--assembly', '--architecture', arg,
                                      module + '.form', 'test.s'], cwd=d, capture_output=True, timeout=60)
                self.assertNotEqual(res.returncode, 0)
                self.assertIn(('declaration ' + law + ' failed type checking').encode(),
                              res.stderr + res.stdout)
                self.assertFalse((d / 'test.s').exists())

    def test_frames(self):
        self.assertEqual(efi_guest.ROOT_ERRORS[76 - 65:], (
            'Zstandard frame', 'expanded digest',
            'direct root options', 'firmware disk', 'root PARTUUID', 'disk Btrfs',
            'disk subvolume', 'disk inode or data', 'disk directory', 'disk archive', 'root UUID',
            'persistent namespace'))
        for result, name in enumerate(efi_guest.ROOT_ERRORS, 65):
            with self.assertRaisesRegex(ValueError, 'Form root rejected: ' + name):
                efi_guest.decode(bytes([result]), 2 * result + 1)
        banner = b'Form Kernel: x86_64\n'
        header = pack('<BH', 3, len(banner)) + banner
        finish = b'\x04\x01\x00\x00'
        wire = header + b'\x01\x04\x00' + finish
        self.assertEqual(efi_guest.decode(wire + finish, 3), (0, finish, b'', banner))
        for bad, status in [(wire, 3), (finish, 3), (header + finish, 5),
                            (wire + finish * 2, 3), (header + b'\x05\x01\x00X', 3),
                            (header + finish[:3], 3), (header + b'\x01\x01\x40', 3)]:
            with self.assertRaises(ValueError):
                efi_guest.decode(bad, status)


if __name__ == '__main__':
    unittest.main()
