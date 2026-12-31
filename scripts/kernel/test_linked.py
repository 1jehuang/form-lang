"""Recheck the whole loaded program without executing any mutated image."""
from pathlib import Path
import os
import struct
import subprocess
import tempfile
import unittest

import linked


class SupervisorLink(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image = linked.IMAGE.read_bytes()
        cls.program = linked.check(cls.image)

    def host_pin(self, data):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            path = Path(d) / 'kernel.elf'
            path.write_bytes(data)
            return subprocess.run(['bash', linked.HERE/'check-link.sh', path],
                                  capture_output=True, timeout=10).returncode

    def test_inventory(self):
        p = self.program
        self.assertEqual((len(linked.RAW), len(p.starts), len(p.calls), len(p.text)),
                         (25, 1239, 4156, 520154))
        self.assertEqual(self.calls('kernelTrap').count('taskSelf'), 1)
        self.assertEqual(self.calls('kernelTrap').count('signalDispatch'), 2)
        # The common proc bootstrap registers fdinfo. File counters still
        # have their own root-only registration and separate tag dispatch.
        self.assertEqual(self.calls('procBoot')[:3], ['nsDir'] * 3)
        self.assertEqual(self.calls('procFilesBoot'), ['nsDir'] + ['nsAdd'] * 3)
        self.assertEqual(self.calls('selfOpen')[-5:],
                         ['statChild', 'statNumber', 'fdEntry', 'pdState', 'procFile'])
        self.assertEqual(self.calls('procRenderNode')[-3:], ['procFilesRead', 'piLine', 'piLine'])
        # The last shared reference can be held only by an in-flight fd.
        self.assertEqual(self.calls('flockDrop'), ['recordClose'])
        self.assertEqual(self.calls('msgDrop'), ['loanDrop', 'flockDrop', 'eventForget', 'pipeClose'])
        self.assertEqual(self.calls('recordClose'), ['taskPid', 'rlReplace'])
        # Empty setgroups checks the image owner, not the supplied pointer.
        self.assertEqual(self.calls('identityCall').count('imageUid'), 4)
        self.assertEqual(self.calls('kExit'),
                         ['volumeSync', 'putByte', 'kPuts', 'kHex', 'putByte', 'kFinish'])
        self.assertTrue({'kBegin', 'kFinish', 'imageUid', 'taskHandoff', 'fdInputCount',
                         'cpuCount', 'taskBound', 'stampSet', 'pinRoom', 'pinSpan', 'ptyOpen', 'bootCommand',
                         'fbAdmit', 'fbInfo', 'fbIO', 'fdIO', 'fdTransfer', 'bvOperation',
                         'bvCell', 'bvAttach', 'bvUmount', 'bvChange',
                         'keyPump', 'keyEvent', 'keyFrame', 'keyDecode', 'keyReady', 'keyInfo', 'keyIO',
                         'vtStart', 'vtInfo', 'vtIO', 'vtSet', 'vtLetter', 'vtChar',
                         'vtNav', 'vtAction', 'vtPump', 'vdStart', 'vdCommit', 'vdWait',
                         'vdHide', 'vdMap', 'vdSlot',
                         'vrChosen', 'vrParse', 'ccHeads', 'ctTop',
                         'cbOpen', 'ccGraph', 'ciRead', 'cqEncode', 'cvPublish', 'cvCommit'} <= p.starts.keys() - linked.RAW.keys())
        # Scalar and vector paths must not add a call frame to ordinary I/O.
        start = p.starts['fdIO']
        end = min(pc for pc in p.starts.values() if pc > start)
        direct = [callee for pc, callee, _ in p.calls if start <= pc < end]
        self.assertEqual(direct.count('vtIO'), 2)
        self.assertEqual(direct.count('keyIO'), 2)
        self.assertEqual(direct.count('fbIO'), 2)
        self.assertEqual(direct.count('fdTransfer'), 2)
        self.assertEqual(sorted(p.bounds.values()), [5, 19, 20, 24, 32, 43])
        self.assertEqual(len({d for d, _, _, _ in p.print_sites}), 10)
        shared = p.sites['kernelStart', 96]
        self.assertEqual(sorted(value for _, use, _, value in p.print_sites if use == shared),
                         [b'Form Kernel: executable refused'] * 2 +
                         [b'Form Kernel: invalid boot data'] * 2 + [b'Form Kernel: stack unavailable'])
        self.assertEqual((linked.HERE/'linked.sha256').read_text(), p.digest + '  -\n')
        self.assertEqual(self.host_pin(self.image), 0)

    def calls(self, name):
        # Static call order within a linked procedure, not execution order.
        p = self.program
        start = p.starts[name]
        end = min((pc for pc in p.starts.values() if pc > start), default=len(p.text))
        return [callee for pc, callee, _ in sorted(p.calls) if start <= pc < end]

    def test_stack_prices(self):
        # Early measurement, not a proof. Link.check matched every aligned frame
        # and Link.finish checked the call targets. BindLedger charges words.
        procs, _, _ = linked.inventory(linked.HERE)
        frame = {name: 2 + linked.align(len(p.slots), 2) for name, p in procs.items()}
        self.assertEqual(len(linked.RAW), 25)
        price = dict.fromkeys(linked.RAW, 1)
        price.update(kIdle=25, getEntropy=2)
        price.update(frame)
        cap = 225
        for name, arity in {'spWalk': 5, 'elfObject': 3, 'eventReady': 1, 'evScan': 3}.items():
            self.assertEqual(len(procs[name].args), arity, name)
        discounts = {('spWalk', 'spWalk'), ('elfObject', 'elfObject'), ('eventReady', 'evScan')}
        edges = [(owner, target) for owner in procs for target in self.calls(owner)]
        self.assertEqual(len(edges) + 2, len(self.program.calls))  # plus the two entry calls
        for _ in range(len(procs) + 1):
            before = price.copy()
            for owner, target in edges:
                fee = price[target]
                if (owner, target) in discounts:
                    fee = max(0, fee - 42)
                self.assertLessEqual(fee, cap, f'{owner} -> {target} stack price (words)')
                price[owner] = max(price[owner], frame[owner] + fee)
            if price == before:
                break
        else:
            self.fail('stack prices did not converge')
        for root in ('kernelStart', 'kernelTrap'):
            with self.subTest(root=root):
                self.assertLessEqual(price[root], cap, f'{root} stack price (words)')

    def test_persistent_attribute_sites(self):
        # Child attributes lie between the reference and the optional extent.
        # Restore validates the packed item again before installing it.
        self.assertEqual(self.calls('coBody'), ['coInode', 'ctPut', 'kCopy', 'coXEmit',
                                                'ctPut', 'kCopy', 'ctPut'])
        self.assertEqual(self.calls('coXEmit'), ['coXOwner', 'coXPick', 'coXItem'])
        self.assertEqual(self.calls('coXPick'), ['ciUser', 'ciHash'])
        self.assertEqual(self.calls('coXItem'), ['ciHash', 'ctPut', 'kCopy', 'kCopy'])
        self.assertEqual(self.calls('ciFile'), ['ctItem', 'ciAlloc', 'ciInode', 'ciRef',
                                                'ciAttrs', 'ctItem', 'ciTarget', 'ctItem', 'ciExtent'])
        self.assertEqual(self.calls('ciAttrs'), ['ciAttr'])
        self.assertEqual(self.calls('ciAttr'), ['ctItem', 'ctZero', 'ciUser', 'ciHash'])
        self.assertEqual(self.calls('volumeMount'), ['devVolume', 'vrChosen', 'vmMap', 'nsAdd',
                                                     'volumeRestore', 'vxRestore'])
        self.assertEqual(self.calls('vxRestore'), ['vdSource', 'vxOne'])
        self.assertEqual(self.calls('vxOne'), ['ciAttr', 'fsAt', 'nsVolume', 'fsName', 'cuKind',
                                               'nsLen', 'vpPath', 'vrPrefix', 'ctEqual', 'vxPut'])
        self.assertEqual(self.calls('vxPut'), ['kCopy', 'xaInstall'])

    def test_writable_root_sites(self):
        self.assertEqual(self.calls('vrChosen'), ['vrSelect', 'vdSource'])
        self.assertEqual(self.calls('vrSelect'), ['vrWants', 'imageUid', 'nsLen',
                                                  'vrRequest', 'vdSource', 'vrIdentity'])
        self.assertEqual(self.calls('vrRequest'), ['vrParse', 'vrParse'])
        self.assertEqual(self.calls('vrParse'), ['kStrEq', 'vrUuid'])
        self.assertEqual(self.calls('ccGraph'), ['ccSeed', 'ccIndex', 'ccHeads', 'ccReloc',
                                                 'ciRead', 'ccRuns', 'ckAux', 'kZero', 'cxExtent',
                                                 'ccLedger', 'kZero', 'cxFree', 'ccLedger'])
        # The optional ninth header precedes validation of the top-level @ link.
        self.assertEqual(self.calls('ccHeads'), ['ctHead'] * 9 + ['ctTop'])
        self.assertEqual(self.calls('ctTop'), ['ctItem'] * 4 + ['ctEqual'])
        self.assertEqual(self.calls('nsImport'), ['nsKind', 'nsAdd'])
        self.assertEqual(self.calls('volumeInstall'), ['kAlloc', 'volumeBytes', 'nsLen',
                                                       'nsImport', 'volumeStamp', 'kAlloc'])
        self.assertEqual(self.calls('volumeRow'), ['nsLen', 'vpPath', 'volumeParent', 'vrPack',
                                                   'kCopy', 'kZero', 'volumeShape', 'nsLen',
                                                   'volumeBytes', 'volumeBytes', 'volumeBytes'])
        # The root strings come after the former end of the named data. Bind
        # both selector strings and the last NUL, not just the aligned size.
        _, strings, _ = linked.inventory(linked.HERE)
        named = b''.join(value + b'\0' for value in strings.values())
        self.assertEqual(len(named), 5114)
        self.assertEqual(named[4978:5039], b' rootfstype=btrfs rw\0'
                                            b' rootfstype=btrfs rootflags=subvol=@ rw\0')
        ro = struct.unpack_from('<I', self.image, 52 + 2*32 + 4)[0]
        for pos in (4978, 4999, 5034, len(named) - 1):
            with self.subTest(offset=pos):
                changed = bytearray(self.image)
                changed[ro + pos] ^= 1
                with self.assertRaisesRegex(ValueError, 'wrong literal'):
                    linked.check(changed)
                self.assertNotEqual(self.host_pin(changed), 0)

    def test_nvme_map_sites(self):
        # The flow proofs check that the old leaf is retired before the UC
        # aliases are made live.
        calls = self.calls
        self.assertEqual(calls('vdSlot'), ['kRoot'])
        self.assertEqual(calls('vdHide'), ['kRoot', 'kFlush'])
        self.assertEqual(calls('vdMap'), ['vdFrame', 'vdSlot', 'vdHide',
                                         'kZero', 'kZero', 'kFlush'])

    def test_framebuffer_width_sites(self):
        # Pin both ends of the exclusive 1 TiB aperture and the distinct
        # handoff-width limit. Never run the deliberately altered images.
        p = self.program
        def offsets(proc, code, count=1):
            start = p.starts[proc]
            end = min(pc for pc in p.starts.values() if pc > start)
            text = p.text[start:end]
            self.assertEqual(text.count(code), count)
            pos = 0
            for _ in range(count):
                at = text.index(code, pos)
                yield 4096 + start + at
                pos = at + len(code)

        cap = bytes.fromhex('48 b9') + struct.pack('<Q', 1 << 40)
        old = bytes.fromhex('48 b9') + struct.pack('<Q', 1 << 36)
        for proc, actual, wrong, count in (
            ('fbAddress', cap, old, 2),
            ('fbMap', bytes.fromhex('48 8b 80 f0 00 00 00'),
             bytes.fromhex('48 8b 80 e8 00 00 00'), 1),
            ('fbMap', bytes.fromhex('48 c7 c1 24 00 00 00'),
             bytes.fromhex('48 c7 c1 23 00 00 00'), 1),
            ('fbMap', bytes.fromhex('48 c7 c1 34 00 00 00'),
             bytes.fromhex('48 c7 c1 35 00 00 00'), 1),
        ):
            for at in offsets(proc, actual, count):
                with self.subTest(proc=proc, at=at):
                    changed = bytearray(self.image)
                    changed[at:at + len(actual)] = wrong
                    with self.assertRaisesRegex(ValueError, 'wanted .*found'):
                        linked.check(changed)
                    self.assertNotEqual(self.host_pin(changed), 0)

    def test_keyboard_ports(self):
        p = self.program
        offsets = []
        for name, port in [('kbdStatus', 0x64), ('kbdData', 0x60)]:
            offset = p.starts[name]
            self.assertEqual(p.text[offset:offset + 8], bytes([0xb8, 0, 0, 0, 0, 0xe4, port, 0xc3]))
            self.assertEqual(sum(target == name for _, target, _ in p.calls), 1)
            offsets.append(4096 + offset + 6)
        # Same ABI, ports and lengths; only the two authorities are exchanged.
        status, data = offsets
        wrong = bytearray(self.image)
        wrong[status], wrong[data] = wrong[data], wrong[status]
        with self.assertRaisesRegex(ValueError, 'unreviewed raw entry bytes'):
            linked.check(bytes(wrong))
        self.assertNotEqual(self.host_pin(wrong), 0)

    def test_translation_faults(self):
        p = self.program
        # Mutate opcodes, frame and operands, both branch widths, a signed
        # relocation, implicit return and the two data classes independently.
        def site(name, index):
            return 4096 + p.sites[name, index]

        call = next(s for s, target, _ in p.calls if target == 'kPrefix')
        near = next(s for s in p.sites.values() if p.text.startswith(b'\xe9', s))
        ro = struct.unpack_from('<I', self.image, 52 + 2*32 + 4)[0]
        rw = struct.unpack_from('<I', self.image, 52 + 3*32 + 4)[0]
        for label, pos in [
            ('raw body', 4096 + p.starts['kCopy'] + 3),
            ('frame size', 4096 + p.starts['kZero'] + 7),
            ('local', site('kZero', 0) + 3),
            ('load width', site('kPuts', 1) + 6),
            ('conditional branch', site('kPuts', 2) + 14),
            ('short target', site('kPuts', 5) + 1),
            ('near target', 4096 + near + 1),
            ('call displacement', 4096 + call + 1),
            ('word shift', site('pgFresh', 0) + 7),
            ('literal pointer', site('kernelStart', 0) + 3),
            ('literal terminator', ro + len(b'Form Kernel: x86_64')),
            ('boot data', rw + 32),
            ('zero-fill length', 52 + 3*32 + 20),
            ('final return', 4096 + len(p.text) - 1),
        ]:
            with self.subTest(label=label):
                altered = bytearray(self.image)
                altered[pos] ^= 1
                with self.assertRaises(ValueError):
                    linked.check(altered)
                self.assertNotEqual(self.host_pin(altered), 0)

    def test_print_join(self):
        procs, literals, _ = linked.inventory(linked.HERE)
        # One path to the shared refusal label now passes a writable buffer.
        # At other reaching definitions msg is still an immutable literal.
        body = procs['kernelStart'].body
        body[body.index('msg = addr badStack')] = 'msg = addr arena'
        with self.assertRaisesRegex(ValueError, 'read-only literal'):
            linked.literal_calls(procs, literals)

    def test_short_read(self):
        # No accepting a truncated final MOV or a missing load segment.
        truncated = self.image[:4096 + len(self.program.text) - 1]
        with self.assertRaises(ValueError):
            linked.check(truncated)
        self.assertNotEqual(self.host_pin(truncated), 0)


if __name__ == '__main__':
    unittest.main()
