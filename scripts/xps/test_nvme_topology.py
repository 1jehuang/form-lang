"""Offline vector and firmware transcript controls."""
import unittest

if __package__:
    from . import efi_guest, test_persist_media as media
    from .nvme_topology import pages, reroute, transfer, verify, verify_transfer
else:
    import efi_guest
    import test_persist_media as media
    from nvme_topology import pages, reroute, transfer, verify, verify_transfer


class Topology(unittest.TestCase):
    def test_vectors(self):
        for cmd in (efi_guest._qemu(), media._command(designated=True)):
            original = cmd.copy()
            i = next(i for i, s in enumerate(cmd) if str(s).startswith('nvme,'))
            for case, bus in [('moved', 'pcie.0,addr=0x9'), ('bridge', 'up,addr=0x0'),
                              ('bridge-high', 'up,addr=0x0')]:
                expected = original.copy()
                expected[i] = expected[i].replace('pcie.0,addr=0x5', bus)
                if case == 'bridge':
                    expected[i-1:i-1] = ['-device', 'pcie-root-port,id=up,bus=pcie.0,addr=0x6,chassis=1,slot=6']
                if case == 'bridge-high':
                    expected[expected.index('-m') + 1] = '2560'
                    expected[i-1:i-1] = ['-device', 'pcie-root-port,id=up,bus=pcie.0,addr=0x7,chassis=1,slot=7']
                self.assertEqual(reroute(cmd, case), expected)
                self.assertRaises(ValueError, reroute, expected, case)
            self.assertEqual(reroute(cmd, 'duplicate'), original + [
                '-device', 'nvme,serial=FORMTCG-DUP,id=extra,bus=pcie.0,addr=0x9'])
            self.assertEqual(cmd, original)
            for j in range(len(cmd)):
                bad = cmd.copy()
                bad[j] = str(cmd[j]) + 'x'
                self.assertRaises(ValueError, reroute, bad, 'bridge')

    def test_refusal(self):
        cmd = efi_guest._qemu()
        for bad in (cmd[:-1], cmd + ['-device', 'extra'], tuple(cmd), efi_guest._qemu(virtio=True),
                    efi_guest._qemu(withhold_identity=True), media._command(designated=False)):
            self.assertRaises(ValueError, reroute, bad, 'moved')
        for case in ('Moved', 'bridge ', None, []):
            self.assertRaises(ValueError, reroute, cmd, case)
            self.assertRaises(ValueError, verify, b'', case)

    def test_combinations(self):
        # All must fail even before reading a carrier or creating media.
        for kw in ({'designated': False}, {'short': True}, {'tree': object()},
                   {'scenario': 'slow-5'}, {'scenario': 'header'}):
            self.assertRaises(ValueError, media._boot, None, None, None, None, None,
                              topology='bridge-high', **kw)
        for kw in ({'keys': b'x'}, {'resident': True}, {'virtio': True}):
            self.assertRaises(ValueError, efi_guest._guest, None, None, None, None,
                              efi_guest.media, None, topology='bridge', **kw)

    def test_exact_status(self):
        def receipt(body, status, *, topology):
            self.assertEqual(topology, 'duplicate')
            return efi_guest.decode(body, status)
        for wire, code, expected in ((b'A', 131, 'PCI slot'), (b'W', 175, 'persistent namespace')):
            deny = lambda body, status: media._reject_route('duplicate', expected, receipt, body, status)
            deny(wire, code)
            self.assertRaises(efi_guest.RootRejected, deny, b'B', 133)
            self.assertRaises(ValueError, deny, wire, code - 1)
            self.assertRaises(ValueError, deny, wire + wire, code)
            self.assertRaises(ValueError, media._reject_route, 'duplicate', expected, lambda **kw: 0)

    def test_receipts(self):
        routes = {'duplicate': b'5', 'moved': b'9', 'bridge': b'6,0x0)/Pci(0x0',
                  'bridge-high': b'7,0x0)/Pci(0x0'}
        for case, slot in routes.items():
            line = (b'BdsDxe: starting Boot000A "Synthetic volume" from PciRoot(0x0)/Pci(0x'
                    + slot + b',0x0)/NVMe(0x1,00-00-00-00-00-00-00-00)\r\n')
            verify(line, case)
            verify(line.replace(b'Synthetic volume', b'Other').replace(b'\r', b''), case)
            for other in routes.keys() - {case}:
                self.assertRaises(ValueError, verify, line, other)
            for bad in (line * 2, line[:-2], line.replace(b'starting', b'loading'),
                        line.replace(b'NVMe(0x1', b'NVMe(0x2'), line + b'Exception',
                        line + b'BdsDxe: failed to start', line + b'x' * 8192, bytearray(line)):
                self.assertRaises(ValueError, verify, bad, case)


class Transfer(unittest.TestCase):
    ON = b"pci_nvme_mmio_start_success setting controller enable bit succeeded\n"
    OFF = b"pci_nvme_mmio_stopped cleared controller enable bit\n"
    GPT = (0, 8, 16, 24, 32, 724952, 724960, 724968, 724976, 724984)

    @staticmethod
    def read(lba, blocks=8, cid=0):
        return (f"pci_nvme_read cid {cid} nsid 1 nlb {blocks} "
                f"count {blocks * 512} lba 0x{lba:x}\n").encode()

    def setUp(self):
        self.fw = self.read(1, 1, 65535)
        self.tables = b"".join(map(self.read, self.GPT))
        self.prefix = self.ON + self.fw + self.OFF + self.ON + self.tables
        self.payload = tuple(range(2048, 2176, 8)) + (2048,)
        self.small = self.prefix + b"".join(map(self.read, self.payload)) + self.OFF
        self.large = self.prefix + self.read(2048, 128) + self.read(2048) + self.OFF

    def test_vector(self):
        cmd = efi_guest._qemu()
        original = cmd.copy()
        for limit in (1, 2, 3, 4):
            expected = original[:-1] + [original[-1] + f",mdts={limit}",
                "-trace", "enable=pci_nvme_read", "-trace", "enable=pci_nvme_mmio_start_success",
                "-trace", "enable=pci_nvme_mmio_stopped", "-trace", "enable=pci_nvme_err_mdts"]
            self.assertEqual(transfer(cmd, limit), expected)
            self.assertEqual(cmd, original)
            self.assertRaises(ValueError, transfer, expected, limit)
        for bad in (tuple(cmd), cmd[:-1], cmd + ["-trace", "enable=*"],
                    cmd[:-1] + [cmd[-1] + ",mdts=1"], reroute(cmd, "moved"),
                    media._command(designated=True)):
            self.assertRaises(ValueError, transfer, bad, 4)
        for bad in (True, False, None, 1.0, -1, 0, 5, 1 << 64, "4", "1,serial=x"):
            self.assertRaises(ValueError, transfer, cmd, bad)
            self.assertRaises(ValueError, pages, self.small, bad)

    def test_native_order_and_width(self):
        expected = self.GPT + self.payload
        for limit in (1, 2, 3):
            self.assertEqual(pages(self.small, limit), expected)
            self.assertRaises(ValueError, pages, self.large, limit)
            self.assertRaises(ValueError, pages, self.prefix + self.read(2048, 8 << limit) + self.OFF, limit)
        self.assertEqual(pages(self.large, 4), expected)
        self.assertRaises(ValueError, pages, self.small, 4)
        self.assertRaises(ValueError, pages, self.small.replace(self.fw, self.read(2048, 128)), 4)

    def test_epochs(self):
        events = [self.ON, self.fw, self.OFF, self.ON, self.tables, self.read(2048), self.OFF]
        trace = b"".join(events)
        for i in range(len(events)):
            self.assertRaises(ValueError, pages, b"".join(events[:i] + events[i+1:]), 1)
        for bad in (trace * 2, trace[:-1], bytearray(trace), trace + self.read(0),
                    self.ON + trace, trace + self.OFF, trace + b"pci_nvme_err_mdts\n",
                    trace.replace(self.tables, self.tables[len(self.read(0)):]),
                    trace.replace(self.fw, self.read(1, 1, 65536)),
                    trace.replace(self.fw, self.read(1, 17)),
                    trace.replace(self.fw, self.fw * 22000)):
            self.assertRaises(ValueError, pages, bad, 1)

    def test_bounds(self):
        end = 724992  # 354 MiB in sectors
        for limit, blocks in ((1, 8), (4, 128)):
            start = end - blocks
            trace = self.prefix + self.read(start, blocks) + self.OFF
            self.assertEqual(pages(trace, limit), self.GPT + tuple(range(start, end, 8)))
            for bad in (self.read(start + 8, blocks), self.read(start - 1, blocks),
                        self.read(start, blocks, 1), self.read(start, blocks).replace(b"nsid 1", b"nsid 2"),
                        self.read(start, blocks).replace(b"count ", b"count 1")):
                self.assertRaises(ValueError, pages, self.prefix + bad + self.OFF, limit)

    def test_snapshot_receipt(self):
        line = (b"BdsDxe: starting Boot0001 \"Fixture\" from PciRoot(0x0)/Pci(0x5,0x0)/"
                b"NVMe(0x1,00-00-00-00-00-00-00-00)\r\n")
        verify_transfer(line)
        for bad in (line * 2, line[:-2], line.replace(b"0x5", b"0x9"), line + b"Error"):
            self.assertRaises(ValueError, verify_transfer, bad)
