"""Run with python3 -B scripts/kernel/test_raw_footprint.py PATH_TO_FORM."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from raw_footprint import (BUILDER, DESK, DEVICE, EFI, GROUP, MOUNT, NOTICE, NOTICE_ALIASES, ROUTE, SOCKET, ROOT,
                           GRANT, NATIVE, TENANT, XPS_RAW, audit, collect, desktop_bridge, grant_alias, notice_alias,
                           packed, quote, stage_banks)

SEED = ROOT / 'form'


class RawFootprint(unittest.TestCase):
    def test_xps_raw(self):
        data = b''.join(line[8:] for line in (ROOT / XPS_RAW).read_bytes().splitlines(True)
                        if line.startswith(b'machine '))
        for register, offset in zip((b'eax', b'ebx', b'ecx', b'edx'), (b'0', b'4', b'8', b'12')):
            data = data.replace(b'@{XpsId_' + register + b'}', offset)
        row = quote(XPS_RAW, data)
        self.assertEqual(row['exports'], {'xpsCpuid': 0, 'xpsState': 11, 'xpsAdd': 24})
        self.assertEqual(row['labels'], dict(row['exports'], fk_3_xpsCpuid=0, fk_0_xpsState=11,
                                             fk_3_xpsAdd=24, xpsNoState=23))
        self.assertEqual(packed(row), hashlib.sha256(data).hexdigest().encode() +
                         b'piiiKddddotpiKoiiiqiKiityyiYit\0xpsCpuid\x003000xpsState\x000011xpsAdd\x003024\0\0')
        for old, new in ((b'4(%r8)', b'8(%r8)'), (b'jne xpsNoState', b'je xpsNoState'),
                         (b'vpaddq %ymm2', b'vpaddq %ymm1'), (b'.globl xpsAdd', b'.globl wrong')):
            with self.subTest(old=old):
                self.assertEqual(data.count(old), 1)
                # Reject by vocabulary before the digest check, even if repinned.
                with self.assertRaisesRegex(ValueError, 'unexpected'):
                    quote(XPS_RAW, data.replace(old, new))
        with self.assertRaisesRegex(ValueError, 'changed XPS raw assembly'):
            quote(XPS_RAW, data.replace(b'jne xpsNoState\n', b''))
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            quote('other.form', b'fk_0_other:\nvmovdqu (%rdi),%ymm1\nret\n')

    def test_native_efi(self):
        data = b''.join(line[8:] for line in (ROOT / NATIVE).read_bytes().splitlines(True)
                        if line.startswith(b'machine ')).replace(b'@{DeskCell_size}', b'8')
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(desktop_bridge(Path(directory), SEED, True).read_bytes(), data)
        row = quote(NATIVE, data)
        self.assertEqual(row['exports'], dict(nxEntry=0, dsCall=13, dsStart=21, dsAp=32,
                                              nxLaunch=43, nxHalt=47, nxStatus=51, nxData=55, nxDrain=58,
                                              nxTicks=61, nxAuxOn=68, nxAuxNext=71, nxAuxDefaults=74,
                                              nxAuxId=77, nxAuxReport=80))
        self.assertEqual(row['labels']['nxStill'], 49)
        self.assertEqual(row['labels']['deskCpu'], row['exports']['dsAp'])
        self.assertEqual(packed(row), hashlib.sha256(data).hexdigest().encode() +
                         b'ppSii8iicSootSwiiiAStSwwwieiiAStppSiiicSootKiNcKKHjKiItiItKitKKKiiKtiUtiUtiUtiUtiUt\0'
                         b'nxEntry\x002000dsCall\x006013dsStart\x003021dsAp\x001032nxLaunch\x002043'
                         b'nxHalt\x000047nxStatus\x000051nxData\x000055nxDrain\x000058nxTicks\x000061'
                         b'nxAuxOn\x000068nxAuxNext\x000071nxAuxDefaults\x000074nxAuxId\x000077nxAuxReport\x000080\0'
                         b'nxBoot\x004dsWorker\x002nxKernel\x001\0')
        for old, new in ((b'call fk_1_nxKernel', b'call fk_2_dsWorker'),
                         (b'movq %rsi,%rsp', b'movq %rsp,%rsi'), (b'cli', b'cld'),
                         (b'0x64', b'0x60'), (b'0x60', b'0x64'), (b'mfence', b'pause'),
                         (b'jmp nxStill', b'ret'), (b'hlt', b'ret'),
                         (b'rdtsc', b'pause'), (b'shl $32,%rdx', b'shl $31,%rdx'),
                         (b'lfence', b'mfence'), (b'outb %al,$0x64', b'outb %al,$0x60'),
                         (b'$0xa8', b'$0xa7'), (b'$0xd4', b'$0xd3'), (b'$0xf6', b'$0xf5'),
                         (b'$0xf2', b'$0xf4'), (b'$0xf4', b'$0xf2'),
                         (b'3000000', b'0'), (b'call *%rdi', b'call *%rax')):
            with self.subTest(old=old), self.assertRaises(ValueError):
                quote(NATIVE, data.replace(old, new))

    def test_returning_efi(self):
        data = b''.join(line[8:] for line in (ROOT / DESK).read_bytes().splitlines(True)
                        if line.startswith(b'machine ')).replace(b'@{DeskCell_size}', b'8')
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(desktop_bridge(Path(directory), SEED).read_bytes(), data)
        row = quote(DESK, data)
        self.assertEqual(row['exports'], dict(dsEntry=0, dsCall=12, dsStart=20, dsAp=31, dsWide=42))
        self.assertEqual(row['labels']['deskCpu'], row['exports']['dsAp'])
        self.assertEqual(packed(row), hashlib.sha256(data).hexdigest().encode() +
                         b'ppSi8iicSootSwiiiAStSwwwieiiAStppSiiicSootS8w8w8w8w8w8w8888ASt\0'
                         b'dsEntry\x002000dsCall\x006012dsStart\x003020dsAp\x001031dsWide\x002042\0'
                         b'dsMain\x003dsWorker\x002\0')
        for old, new in ((b'3000000', b'0'), (b'fk_2_dsWorker', b'fk_2_other'),
                         (b'leaq deskCpu', b'leaq _start'), (b'movq %rdx,40', b'movq %rdx,32')):
            with self.subTest(old=old):
                self.assertEqual(data.count(old), 1)
                with self.assertRaisesRegex(ValueError, 'unexpected'):
                    quote(DESK, data.replace(old, new))
        for old, new in ((b'$88', b'$56'), (b'fk_3_dsMain', b'fk_2_dsWorker'),
                         (b'72(%rsi)', b'64(%rsi)')):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'changed desktop EFI'):
                quote(DESK, data.replace(old, new))
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            quote(EFI, data)

    def test_grant(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'GrantEntry.s'
            subprocess.run([SEED, '--assembly', GRANT, target], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = target.read_bytes()
        canonical = quote(TENANT, data)
        grant_alias(data, canonical)
        for other in (dict(canonical, path=str(GRANT)), dict(canonical, tape='x'),
                      dict(canonical, exports={})):
            with self.assertRaises(ValueError):
                grant_alias(data, other)
        with self.assertRaises(ValueError):
            grant_alias(data.replace(b'syscall', b'ret', 1), canonical)

    def test_actual(self):
        rows = collect(SEED)
        catalog = (ROOT / 'bootstrap/architecture.form').read_text()
        audit(rows, catalog)
        changed = dict(rows[0], tape='Z' + rows[0]['tape'][1:])
        for bad in (rows[:-1], rows + rows[:1], [changed, *rows[1:]]):
            with self.assertRaises(ValueError):
                audit(bad, catalog)
        audit(rows, catalog)
        self.assertEqual(len(rows), 28)
        self.assertEqual(rows[27]['path'], str(NATIVE))
        self.assertEqual(rows[26]['path'], str(DESK))
        self.assertEqual(rows[25]['path'], str(XPS_RAW))
        self.assertEqual(rows[24]['path'], str(BUILDER))
        self.assertEqual(rows[23]['path'], 'scripts/kernel/HostFork.form')
        boot = rows[16]
        self.assertEqual(boot['path'], 'scripts/xps/BootEntry.form')
        self.assertEqual(boot['tape'], 'ciixZiiiiiiixt')
        self.assertEqual(boot['exports'], {'bootEntry': 0, 'raw': 5})
        with self.assertRaises(ValueError):
            audit(rows[:16] + [dict(boot, tape='i' + boot['tape'][1:]), *rows[17:]], catalog)
        self.assertEqual(rows[17]['path'], 'scripts/xps/MountEntry.form')
        self.assertEqual(rows[17]['tape'], 'ciixZiiiiiiixtiiiiiixt')
        with self.assertRaises(ValueError):
            audit(rows[:17] + [dict(rows[17], tape=boot['tape']), *rows[18:]], catalog)
        self.assertEqual(rows[18]['path'], str(SOCKET))
        self.assertEqual(rows[18]['tape'], 'ciixZiiiiiiixtiixt')
        with self.assertRaises(ValueError):
            audit(rows[:17] + [rows[18], rows[17], *rows[19:]], catalog)
        self.assertEqual(rows[19]['path'], str(DEVICE))
        self.assertEqual(rows[19]['tape'], 'ciixZiiiiiiixtiiiixt')
        with self.assertRaises(ValueError):
            audit(rows[:18] + [rows[19], rows[18], *rows[20:]], catalog)
        self.assertEqual(rows[20]['path'], str(NOTICE))
        self.assertEqual(rows[20]['tape'], 'ciixZiiiiiiixt')
        with self.assertRaises(ValueError):
            audit(rows[:19] + [rows[20], rows[19], *rows[21:]], catalog)
        self.assertEqual(rows[21]['path'], str(GROUP))
        self.assertEqual(rows[21]['tape'], 'ciixZiiiiiiixt')
        with self.assertRaises(ValueError):
            audit(rows[:20] + [rows[21], rows[20], *rows[22:]], catalog)
        self.assertEqual(rows[22]['path'], str(ROUTE))
        self.assertEqual(rows[22]['tape'], 'ciixZiiiiiiixt')
        with self.assertRaises(ValueError):
            audit(rows[:21] + [rows[22], rows[21], *rows[23:]], catalog)
        with self.assertRaises(ValueError):
            audit(rows[:22] + [rows[23], rows[22], *rows[24:]], catalog)
        with self.assertRaises(ValueError):
            audit(rows[:23] + [rows[24], rows[23], *rows[25:]], catalog)
        with self.assertRaises(ValueError):
            audit(rows[:24] + [rows[25], rows[24]], catalog)
        with self.assertRaises(ValueError):
            audit(rows[:25] + [dict(rows[25], tape='Z' + rows[25]['tape'][1:])], catalog)
        self.assertEqual(rows[15]['path'], 'scripts/kernel/EfiEntry.form')
        self.assertEqual([Path(r['path']).stem for r in rows[9:15]],
                         ['RunHost', 'BindHost', 'MonitorHost', 'SealHost', 'PackHost', 'BankHost'])
        binds = {r['path']: r['sha256'] for r in rows if Path(r['path']).stem == 'BindHost'}
        self.assertEqual(set(binds), {'scripts/kernel/BindHost.form',
                                      'scripts/kernel/machine/BindHost.form'})
        self.assertEqual(len(set(binds.values())), 2)
        modules = {Path(row['path']).stem: row for row in rows}
        self.assertTrue({'Vertical', 'Entry', 'FpEntry', 'BindHost', 'form_copy_from_user',
                         'HandoffEntry', 'MapEntry', 'ProbeEntry'} <= modules.keys())
        for row in rows:
            self.assertEqual(len(row['tape']), len(row['instructions']))
            self.assertNotIn('@{', ''.join(row['instructions']))
        syscall = modules['RunHost']
        self.assertEqual(syscall['exports'], {'runSys': 7})
        self.assertEqual(syscall['instructions'][7:], [
            'mov %rcx, %r10', 'mov %r8, %rax', 'xor %r8d, %r8d', 'syscall', 'ret'])
        self.assertEqual(syscall['tape'], 'reciixZiiixt')
        self.assertEqual(packed(syscall)[64:], b'reciixZiiixt\0runSys\x005007\0runMain\x002\0')
        fork = modules['HostFork']
        self.assertEqual(fork['exports'], {'peerFork': 0})
        self.assertEqual(fork['labels']['peerChild'], 11)
        self.assertEqual(fork['instructions'], [
            'mov %rdi, %rsi', 'and $-16, %rsi', 'mov $0x50f00, %edi',
            'xor %edx, %edx', 'xor %r10d, %r10d', 'xor %r8d, %r8d',
            'mov $56, %eax', 'syscall', 'test %rax, %rax', 'jz peerChild',
            'ret', 'call peerLoop', 'mov $126, %edi', 'mov $231, %eax',
            'syscall', 'ud2'])
        self.assertEqual(fork['tape'], 'iiiiiiixiqtciixZ')
        self.assertEqual(packed(fork)[64:],
                         b'iiiiiiixiqtciixZ\0peerFork\x001000\0peerLoop\x000\0')
        copy = modules['form_copy_from_user']
        self.assertEqual(copy['exports'], {'copyUser': 0})
        self.assertEqual(copy['labels']['userLoad'], 4)
        self.assertEqual(copy['labels']['userTable'], 12)
        self.assertEqual(copy['instructions'][0], 'movabs $8, %r8')
        self.assertEqual(copy['tape'], 'iiiq8heeijit')
        self.assertEqual(modules['Vertical']['tape'], 'iiiYt')
        self.assertEqual(modules['ProbeEntry']['tape'].count('A'), 2)
        entry = modules['Entry']
        self.assertEqual(entry['exports']['kbdStatus'], 435)
        self.assertEqual(entry['exports']['kbdData'], 438)
        self.assertEqual(entry['tape'][435:], 'iItiIt')
        self.assertEqual(entry['instructions'][435:], [
            'mov $0,%eax', 'inb $0x64,%al', 'ret', 'mov $0,%eax', 'inb $0x60,%al', 'ret'])
        effects = dict(zip(entry['instructions'], entry['tape']))
        for line, tag in [('rep movsb', 'M'), ('rep stosb', 'B'), ('rep stosq', 'Q'),
                          ('repe scasq', 'R'), ('rep outsb', 'O'), ('lgdt bootGDTR', 'D'),
                          ('lidt bootIDTR', 'T'), ('iretq', 'L'), ('hlt', 'H'),
                          ('rdtsc', 'K'), ('mov 160-120(%rsp),%rsp', 'W')]:
            self.assertEqual(effects[line], tag)

    def test_notice(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'notice.s'
            subprocess.run([SEED, '--assembly', NOTICE, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(NOTICE, data)
        for alias in NOTICE_ALIASES:
            notice_alias(alias, data, row)
            with self.assertRaises(ValueError):
                notice_alias(alias, data.replace(b'syscall', b'ret', 1), row)
            with self.assertRaisesRegex(ValueError, 'different notice adapter authority'):
                notice_alias(alias, data, dict(row, tape='i' + row['tape'][1:]))
        self.assertEqual(row['tape'], 'ciixZiiiiiiixt')
        self.assertEqual(row['exports'], {'noticeEntry': 0, 'raw': 5})
        packed(row)
        for old, new in [(b'%r8, %r10', b'%rdx, %r10'), (b'$60', b'$45'),
                         (b'$60, %eax', b'$60, %rax')]:
            with self.assertRaisesRegex(ValueError, 'unexpected'):
                quote(NOTICE, data.replace(old, new))
        with self.assertRaisesRegex(ValueError, 'changed notice probe assembly'):
            quote(NOTICE, data.replace(b'syscall', b'ret', 1))
        self.assertEqual(quote(NOTICE, data), row)

    def test_group(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'group.s'
            subprocess.run([SEED, '--assembly', GROUP, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(GROUP, data)
        self.assertEqual(row['tape'], 'ciixZiiiiiiixt')
        self.assertEqual(row['exports'], {'groupEntry': 0, 'raw': 5})
        packed(row)
        for old, new in [(b'%r8, %r10', b'%rdx, %r10'), (b'$60', b'$45'),
                         (b'$60, %eax', b'$60, %rax')]:
            with self.assertRaisesRegex(ValueError, 'unexpected'):
                quote(GROUP, data.replace(old, new))
        with self.assertRaisesRegex(ValueError, 'changed group probe assembly'):
            quote(GROUP, data.replace(b'syscall', b'ret', 1))
        self.assertEqual(quote(GROUP, data), row)

    def test_route(self):
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            # Full peer verification also checks peers unrelated to this
            # entry. Use the actual sibling set, including their imports.
            for member in (ROOT / ROUTE.parent).glob('*.form'):
                shutil.copyfile(member, stage / member.name)
            source = stage / ROUTE.name
            out = stage / 'route.s'
            subprocess.run([SEED, '--assembly', source, out], cwd=stage, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
            row = quote(ROUTE, data)
            self.assertEqual(row['tape'], 'ciixZiiiiiiixt')
            self.assertEqual(row['exports'], {'routeEntry': 0, 'raw': 5})
            self.assertTrue(packed(row).endswith(b'raw\x006005\0observe\x000\0'))
            for before, after in [(b'%r9, %r8', b'%rdi, %r8'), (b'%r8, %r10', b'%rcx, %r10'),
                                  (b'$60', b'$45'), (b'mov %r9, %r8', b'xor %r8d, %r8d')]:
                with self.assertRaisesRegex(ValueError, 'unexpected'):
                    quote(ROUTE, data.replace(before, after))
            with self.assertRaisesRegex(ValueError, 'changed route probe assembly'):
                quote(ROUTE, data.replace(b'syscall', b'ret', 1))
            self.assertEqual(quote(ROUTE, data), row)

            # A matching source pin cannot confer a different syscall adapter.
            def pin(entry):
                h = hashlib.sha256(b'RouteEntry\0' + entry + b'\0')
                for name in ('SleepLayout', 'XpsWords'):
                    h.update(name.encode() + b'\0' + (stage / (name + '.form')).read_bytes() + b'\0')
                return h.hexdigest().encode()

            original = source.read_bytes()
            changed = original.replace(b'mov %r9, %r8', b'mov %rdi, %r8')
            self.assertNotEqual(original, changed)
            profile = stage / 'RouteContract.form'
            template = profile.read_bytes()
            self.assertEqual(template.count(pin(original)), 1)
            source.write_bytes(changed)
            profile.write_bytes(template.replace(pin(original), pin(changed)))
            refused = stage / 'refused.s'
            run = subprocess.run([SEED, '--assembly', source, refused], cwd=stage, capture_output=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn(b'invalid, cyclic or excessive architecture flow', run.stdout + run.stderr)
            self.assertFalse(refused.exists())
            source.write_bytes(original)
            profile.write_bytes(template)
            subprocess.run([SEED, '--assembly', source, refused], cwd=stage, check=True,
                           stdout=subprocess.DEVNULL)
            self.assertEqual(refused.read_bytes(), data)

    def test_device(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'device.s'
            subprocess.run([SEED, '--assembly', DEVICE, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(DEVICE, data)
        self.assertEqual(row['tape'], 'ciixZiiiiiiixtiiiixt')
        self.assertEqual(row['exports'], {'deviceEntry': 0, 'raw': 5, 'attach': 14})
        packed(row)
        with self.assertRaisesRegex(ValueError, 'changed device probe assembly'):
            quote(DEVICE, data.replace(b'$165, %eax', b'$60, %eax'))
        with self.assertRaises(ValueError):
            quote(DEVICE, data.replace(b'mov %rdx, %r10', b'mov %rcx, %r10'))
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            quote(DEVICE, data.replace(b'$165, %eax', b'$165, %rax'))
        self.assertEqual(quote(DEVICE, data), row)

    def test_socket(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'socket.s'
            subprocess.run([SEED, '--assembly', SOCKET, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(SOCKET, data)
        self.assertEqual(row['tape'], 'ciixZiiiiiiixtiixt')
        self.assertEqual(row['exports'], {'socketEntry': 0, 'raw': 5, 'receive': 14})
        packed(row)
        with self.assertRaisesRegex(ValueError, 'changed socket probe assembly'):
            quote(SOCKET, data.replace(b'mov $45, %eax', b'mov $60, %eax'))
        with self.assertRaises(ValueError):
            quote(SOCKET, data.replace(b'mov %rcx, %r10', b'mov %rcx, %rdx'))
        with self.assertRaises(ValueError):
            quote(SOCKET, data.replace(b'$45, %eax', b'$45, %rax'))
        self.assertEqual(quote(SOCKET, data), row)

    def test_builder(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'builder.s'
            subprocess.run([SEED, '--assembly', BUILDER, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(BUILDER, data)
        self.assertEqual(row['exports'], {'raw': 6})
        self.assertEqual(row['tape'], 'iciixZiiiiixt')
        packed(row)
        for old, new in ((b'%r10', b'%rcx'), (b'$60,', b'$61,'),
                         (b'mov %rax, %rdi', b'mov %rsp, %rdi')):
            self.assertIn(old, data)
            with self.assertRaises(ValueError):
                quote(BUILDER, data.replace(old, new))
        self.assertEqual(quote(BUILDER, data), row)

    def test_mount(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'mount.s'
            subprocess.run([SEED, '--assembly', MOUNT, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(MOUNT, data)
        self.assertEqual(row['tape'], 'ciixZiiiiiiixtiiiiiixt')
        self.assertEqual(row['exports'], {'mountEntry': 0, 'raw': 5, 'statMount': 14})
        self.assertTrue(packed(row).endswith(b'observe\x000\x00'))
        with self.assertRaisesRegex(ValueError, 'changed mount probe assembly'):
            quote(MOUNT, data.replace(b'mov $332, %eax', b'mov $60, %eax'))
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            quote(MOUNT, data.replace(b'$0x1001', b'$0x1002'))
        self.assertEqual(quote(MOUNT, data), row)

    def test_efi(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'efi.s'
            subprocess.run([SEED, '--assembly', EFI, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            data = out.read_bytes()
        row = quote(EFI, data)
        self.assertEqual(row['tape'], 'pppSiieiqKiqiKiqiiKiqiqiqiiKiqiiqiKiiiwiKiiq8iicjiSoootSwiiiASt'
                         'iiMtKHjKiiepCESpepkiKKKKiKiKiKiiJ'
                         'KiiiQtiiiiVi3tiiiiViiii5tKtKtiUUj'
                         'piKiiqiiqiKiqiqiqiKiqeoteotiotehehtiqiiqiiqiqi4iiq4qi4qKqjiddi4qKqj'
                         'iiKiqiiiKKKititKKiiiiKKKiiiqiqqjKiiiieiMdedededehKt'
                         'KiKKiiDKiiKJiKKK4iKeKiKiKKiKJiiKii8qiq4qijiiiimqiNiiii8Aiqi18iieiJKHj'
                         'KNihhhhiehehhbihihihihihdbehTpepkiKKKiKKiKbeheibdbdiiqebdbdTiiiKiiK'
                         'ieiKiiiKiKiKiKiqiqiqi4iiqddddd4iqjiqiKiqiiiKiiKiiKiiKiiKKHK8qKhjKHK8'
                         'qKmii8hiiiiqiq8q8qiihiKiMiq8iiiqiiiijhiKhh8ehehi8q8q8q8q8q8q8iihiKKK'
                         'Ki8iiKi8iiKG8KNoooooooooooooooSLppjppjppjppjppjppjppjppjpjppjpjpjpjp'
                         'jpjppjppjpjppjppjppjpjppjppjppjppjppjppjppjpjpjppjppjLhNpPpppppipppp'
                         'pppppppppppKirq8qidjiiiKmrqoooooooooooooooSLrqrq8KhiiiiMNiFeiiMiiKii'
                         'hiKiih8iqiqmhjmhjmhmKhiK8qqjKi8KKhHj')
        self.assertEqual({k: v for k, v in row['exports'].items() if k.startswith('sm')},
                         dict(smCpu=129, smBounds=159, smSend=164, smDelay=211, smArm=228))
        self.assertEqual([row['labels'][name] for name in ('smBegin', 'smFlat', 'smLong', 'smPark')],
                         [247, 259, 276, 313])
        self.assertEqual([row['labels'][name] for name in ('apHigh', 'apClone', 'apVectors',
                                                          'apSys', 'apTrap', 'apDone', 'apDead')],
                         [316, 461, 551, 641, 650, 742, 757])
        self.assertEqual(row['instructions'][757:], ['hlt', 'jmp apDead'])
        self.assertEqual(row['instructions'][247:259], [
            'cli', 'cld', 'movw %cs,%ax', 'movw %ax,%ds', 'movzwl %ax,%ebp', 'shll $4,%ebp',
            'lgdtl (smGdtr-smBegin)', 'movl %cr0,%eax', 'andl $0x9ffffff3,%eax',
            'orl $0x10023,%eax', 'movl %eax,%cr0', 'ljmpl $8,$0'])
        for old, new in [(b'.code16', b'.code32'), (b'.code16', b'.code18'),
                         (b'ljmpl $8,$0', b'ljmpl $24,$0'),
                         (b'0x41010(%rdi)', b'0x41008(%rdi)'),
                         (b'lock cmpxchgq', b'cmpxchgq'), (b'0x42000(%rdi', b'0x42008(%rdi'),
                         (b'0x310(%r8)', b'0x300(%r8)'), (b'0x830,%ecx', b'0x832,%ecx'),
                         (b'movq %rax,0x8058(%r12)', b'movq %rax,0x8060(%r12)'),
                         (b'0x8000000000000001,%rdx', b'0x8000000000000007,%rdx'),
                         (b'movq %rsp,-0x7fffdfc0', b'movq %rsp,-0x7fffdfc8'),
                         (b'leaq apSys(%rip)', b'leaq apDead(%rip)'),
                         (b'loop apGates', b'loop apGates\nmovb $0xee,2101(%rdi)'),
                         (b'apDead-smBegin+3', b'apDead-smBegin+2'),
                         (b'0xc4000(%rdi', b'0xc0000(%rdi'), (b'fk_3_smWorker', b'fk_3_efiTable')]:
            self.assertEqual(data.count(old), 1)
            with self.subTest(old=old), self.assertRaises(ValueError):
                quote(EFI, data.replace(old, new))
        self.assertEqual(row['exports']['efiInvoke'], 55)
        self.assertEqual(row['labels']['efiFeatures'], 26)
        self.assertEqual(row['instructions'][16:26], [
            'xorl %r9d,%r9d', 'movl $0x40000000,%eax', 'cpuid',
            'cmpl $0x54474354,%ebx', 'jne efiFeatures', 'cmpl $0x43544743,%ecx',
            'jne efiFeatures', 'cmpl $0x47435447,%edx', 'jne efiFeatures', 'movl $1,%r9d'])
        self.assertEqual(row['instructions'][30:39], [
            'movl $36,%r8d', 'cmpl $0x80000008,%eax', 'jb efiWidth',
            'movl $0x80000008,%eax', 'cpuid', 'movzbl %al,%r8d', 'shlq $32,%r9',
            'orq %r9,%r8', 'movq %r8,40(%rsp)'])
        self.assertNotIn('efiReadMap', row['exports'])
        self.assertTrue(packed(row).endswith(b'\0efiLoad\0004\0'))
        for old, new in [(b'movq %r9,32(%rsp)', b'movq %r9,24(%rsp)'),
                         (b'movq %r9,32(%rsp)', b'movq %rax,32(%rsp)'),
                         (b'pushw $23', b'pushq $23'), (b'lretq', b'ret'),
                         (b'lgdt (%rsp)', b'lgdt 8(%rsp)'), (b'.code32', b'.code64'),
                         (b'.code64', b''), (b'.balign 8', b'.balign 4'),
                         (b'00cf9300', b'00cf9200'), (b'.globl _start', b''),
                         (b'fk_2_efiMain:', b'fk_1_efiMain:'), (b'jmp *%edx', b'jmp *%eax')]:
            self.assertIn(old, data)
            with self.subTest(old=old), self.assertRaises(ValueError):
                quote(EFI, data.replace(old, new))
        with self.assertRaisesRegex(ValueError, 'unexpected .*movl'):
            quote(EFI, data.replace(b'movl $0xcfc,%edx', b'movl $0xcfd,%edx'))
        with self.assertRaisesRegex(ValueError, 'changed EFI assembly'):
            quote(EFI, data.replace(b'outw %ax,%dx', b'outl %eax,%dx'))
        # Same effects, different CPUID condition, destination or PCI operands.
        for old, new in [(b'movl $0x80000008,%eax', b'movl $0x80000001,%eax'),
                         (b'xorl %r9d,%r9d', b'movl $1,%r9d'),
                         (b'jne efiFeatures', b'jne efiUnsupported'),
                         (b'jb efiWidth', b'jb efiUnsupported'),
                         (b'movq %r8,40(%rsp)', b'movq %r9,32(%rsp)'),
                         (b'andl $0xfffffc,%eax', b'andl $0xffff00,%eax'),
                         (b'andl $0xffff00,%eax', b'andl $0xfffffc,%eax'),
                         (b'orl $0x80000004,%eax', b'orl $0x80000000,%eax'),
                         (b'movl $0xcf8,%edx', b'movl $0xcfc,%edx'),
                         (b'andl $4,%eax', b'orl $0x402,%eax')]:
            self.assertIn(old, data)
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'changed EFI assembly'):
                quote(EFI, data.replace(old, new, 1))
        self.assertEqual(quote(EFI, data), row)

    def test_efi_source_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            # EfiProfile checks sibling modules beyond the EfiEntry imports.
            for path in (ROOT / EFI.parent).glob('*.form'):
                shutil.copyfile(path, stage / path.name)
            source = stage / EFI.name
            profile = stage / 'EfiProfile.form'
            original = source.read_bytes()
            template = profile.read_bytes()

            def pin(data):
                h = hashlib.sha256(b'EfiEntry\0' + data + b'\0')
                for unit in ('EfiLayout', 'Virtual', 'Frame'):
                    h.update(unit.encode() + b'\0' + (stage / (unit + '.form')).read_bytes() + b'\0')
                return h.hexdigest().encode()

            digest = pin(original)
            self.assertEqual(template.count(digest), 1)
            for old, new, repin in [(b'andl $4,%eax', b'andl $0,%eax', False),
                                    (b'ljmpl $24,$0', b'ljmpl $8,$0', True),
                                    (b'lock cmpxchgq', b'cmpxchgq', True),
                                    (b'fk_3_smWorker', b'fk_3_efiTable', True),
                                    (b'leaq apSys(%rip)', b'leaq apDead(%rip)', True),
                                    (b'movq $3,(%rdi)', b'movq $2,(%rdi)', True),
                                    (b'0x8000000000000001,%rdx', b'0x8000000000000003,%rdx', True),
                                    (b'0x50000(%edi)', b'0x51000(%edi)', True),
                                    (b'andl $4,%eax', b'andl $0,%eax', True),
                                    (b'movl $36,%r8d', b'movl $52,%r8d', True),
                                    (b'xorl %r9d,%r9d', b'movl $1,%r9d', True),
                                    (b'shlq $32,%r9', b'shlq $31,%r9', True),
                                    (b'jb efiWidth', b'jb efiUnsupported', True),
                                    (b'cmpl $0x80000008', b'cmpl $0x80000001', True),
                                    (b'movl $0x80000008', b'movl $0x80000001', True),
                                    (b'movzbl %al,%r8d', b'movzbl %ah,%edx', True),
                                    (b'movq %r8,40(%rsp)', b'movq %r9,32(%rsp)', True),
                                    (b'outw %ax,%dx', b'outl %eax,%dx', True),
                                    (b'andl $0xfffffc,%eax', b'andl $0xffff00,%eax', True)]:
                with self.subTest(old=old, repin=repin):
                    self.assertEqual(original.count(old), 1)
                    changed = original.replace(old, new)
                    out = stage / 'changed.s'
                    try:
                        source.write_bytes(changed)
                        if repin:
                            profile.write_bytes(template.replace(digest, pin(changed)))
                        run = subprocess.run([SEED, '--assembly', source, out], cwd=stage, capture_output=True)
                    finally:
                        source.write_bytes(original)
                        profile.write_bytes(template)
                    error = run.stdout + run.stderr
                    self.assertNotEqual(run.returncode, 0)
                    self.assertFalse(out.exists())
                    stale = b'architecture source closure differs'
                    if repin:
                        self.assertNotIn(stale, error)
                        self.assertIn(b'invalid, cyclic or excessive architecture flow', error)
                    else:
                        self.assertIn(stale, error)
            healthy = stage / 'healthy.s'
            subprocess.run([SEED, '--assembly', source, healthy], cwd=stage, check=True,
                           stdout=subprocess.DEVNULL)
            quote(EFI, healthy.read_bytes())

    def test_bank_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            paths, identity = stage_banks(stage)
            host = stage / 'RunHost.form'
            original = host.read_bytes()
            changed = original.replace(b'mov $231, %eax', b'mov $60, %eax')
            self.assertNotEqual(original, changed)
            accepted = []
            for i, (data, suffix) in enumerate([(original, ''), (changed, ''),
                                               (original, ' Extra'), (original, None),
                                               (original, '')]):
                host.write_bytes(data)
                profile = identity + suffix if suffix is not None else identity.rsplit(' ', 1)[0]
                out = stage / f'{i}.s'
                result = subprocess.run([SEED, '--assembly', '--architecture', profile, host, out],
                                        cwd=stage, capture_output=True)
                if i in (0, 4):
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    accepted.append(quote(paths[0], out.read_bytes()))
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(out.exists())
            self.assertEqual(*accepted)
            self.assertEqual(accepted[0]['tape'], 'reciixZiiixt')

    def test_reject(self):
        prefix = b'.text\nfk_0_example:\n'
        for bad in [b'push $4097', b'mov $232, %eax', b'.byte 0x90', b'.code32\nret', b'lgdt bootGDTR', b'rep movsq',
                    b'call peerLoop', b'jz peerChild', b'mov $0x50f00, %edi',
                    b'call *(%rdi)', b'pop %rsp', b'ret; syscall', b'fk_1_example:\nret',
                    b'.data\nret', b'ret\nfk_1_end:', b'.long 0x1f80', b'']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                quote('example', prefix + bad)

    def test_host_catalog_binding(self):
        # Change and re-pin the entire Form closure; the compiler's separate
        # assembly inventory must still reject both raw host authorities.
        for name, before, after, imports in (
                ('RunHost', b'machine mov %r8, %rax', b'machine mov %rax, %rdi',
                 ('LaunchABI', 'TenantBoot')),
                ('RunHost', b'machine xor %r8d, %r8d\n', b'',
                 ('LaunchABI', 'TenantBoot')),
                ('HostFork', b'machine call peerLoop', b'machine ret', ('Frame',))):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                stage = Path(tmp)
                stage_banks(stage)
                source = stage / (name + '.form')
                profile = stage / 'BanksProfile.form'
                original = source.read_bytes()
                template = profile.read_bytes()
                self.assertEqual(original.count(before), 1)
                changed = original.replace(before, after)

                def pin(data):
                    h = hashlib.sha256(name.encode() + b'\0' + data + b'\0')
                    for unit in imports:
                        h.update(unit.encode() + b'\0' + (stage / (unit + '.form')).read_bytes() + b'\0')
                    return h.hexdigest().encode()

                self.assertEqual(template.count(pin(original)), 1)
                source.write_bytes(changed)
                profile.write_bytes(template.replace(pin(original), pin(changed)))
                out = stage / 'changed.s'
                run = subprocess.run([SEED, '--assembly', source, out], cwd=stage, capture_output=True)
                self.assertNotEqual(run.returncode, 0)
                error = run.stdout + run.stderr
                self.assertNotIn(b'architecture source closure differs', error)
                self.assertIn(b'invalid, cyclic or excessive architecture flow', error)
                self.assertFalse(out.exists())

    def test_clock_frame_binding(self):
        # Reject on the actual law, not on a profile checksum or missing peer.
        directory = ROOT / 'scripts/kernel'
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            for name in ('Entry', 'Frame', 'EntryContract'):
                shutil.copyfile(directory / (name + '.form'), stage / (name + '.form'))
            profile = (directory / 'Architecture.form').read_text()
            old = 'trust kClock 0 assume ArchReady ArchNone ArchNone '
            self.assertEqual(profile.count(old), 1)
            changed = 'trust kClock 0 assume ArchReady ArchNone ArchAll '
            (stage / 'Architecture.form').write_text(profile.replace(old, changed))
            out = stage / 'changed.s'
            run = subprocess.run([SEED, '--assembly', 'Entry.form', out], cwd=stage, capture_output=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn(b'declaration ArchLaw_clockFrame failed type checking', run.stderr)
            self.assertFalse(out.exists())

    def test_keyboard_catalog_binding(self):
        # The CPU reads the same number of bytes if both ports are swapped.
        # Even an independently updated source closure must not allow that.
        directory = ROOT / 'scripts/kernel'
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            for module in directory.glob('*.form'):
                shutil.copyfile(module, stage / module.name)
            profile = stage / 'Architecture.form'
            template = profile.read_bytes()
            source = stage / 'Entry.form'
            original = source.read_bytes()
            frame = (stage / 'Frame.form').read_bytes()
            contract = (stage / 'EntryContract.form').read_bytes()

            def pin(code):
                return hashlib.sha256(b'Entry\0' + code + b'\0Frame\0' + frame +
                                      b'\0EntryContract\0' + contract + b'\0').hexdigest().encode()

            self.assertEqual(template.count(pin(original)), 1)
            for old, new in ((b'inb $0x60,%al', b'inb $0x64,%al'),
                             (b'inb $0x64,%al', b'inb $0x60,%al')):
                with self.subTest(port=old):
                    self.assertEqual(original.count(old), 1)
                    mutated = original.replace(old, new)
                    profile.write_bytes(template.replace(pin(original), pin(mutated)))
                    source.write_bytes(mutated)
                    out = stage / 'changed.s'
                    run = subprocess.run([SEED, '--assembly', source, out], cwd=stage, capture_output=True)
                    self.assertNotEqual(run.returncode, 0)
                    self.assertNotIn(b'architecture source closure differs', run.stdout + run.stderr)
                    self.assertIn(b'invalid, cyclic or excessive architecture flow', run.stdout + run.stderr)
                    self.assertFalse(out.exists())

    def test_source_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'Vertical.form'
            for name in ('Vertical.form', 'VerticalBounds.form'):
                shutil.copyfile(ROOT / 'examples/levenshtein' / name, Path(tmp) / name)
            original = source.read_bytes()
            results = []
            profile = source.with_name('VerticalBounds.form')
            template = profile.read_bytes()
            changed = original.replace(b'machine ret', b'machine ud2')

            def pin(data):
                return hashlib.sha256(b'Vertical\0' + data + b'\0').hexdigest().encode()

            self.assertIn(pin(original), template)
            for i, content in enumerate([original, changed, changed, original]):
                profile.write_bytes(template.replace(pin(original), pin(content)) if i == 2 else template)
                source.write_bytes(content)
                out = Path(tmp) / f'{i}.s'
                run = subprocess.run([SEED, '--assembly', source, out], capture_output=True)
                if i in (1, 2):
                    self.assertNotEqual(run.returncode, 0)
                    error = (b'architecture source closure differs' if i == 1 else
                             b'invalid, cyclic or excessive architecture flow')
                    self.assertIn(error, run.stdout + run.stderr)
                    self.assertFalse(out.exists())
                    continue
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                data = out.read_bytes()
                row = quote(source.name, data)
                self.assertEqual(row['sha256'], hashlib.sha256(data).hexdigest())
                results.append(row)
            self.assertEqual(results[0], results[1])


if __name__ == '__main__':
    if len(sys.argv) > 1:
        SEED = Path(sys.argv.pop(1)).resolve()
    unittest.main()
