"""Offline inventory controls, no guest or device access."""
import unittest
from copy import deepcopy

if __package__:
    from . import nvme_topology, padded_panel, station_board as board
else:
    import nvme_topology, padded_panel, station_board as board


class Station(unittest.TestCase):
    def test_command(self):
        source = list(nvme_topology._MEDIA)
        expected = nvme_topology.reroute(source, 'bridge')
        port = 'pcie-root-port,id=up,bus=pcie.0,addr=0x6,chassis=1,slot=6'
        expected[expected.index(port)] = port + ',hotplug=off'
        expected[expected.index('-smp') + 1] = '16,sockets=1,cores=16,threads=1'
        expected.extend(['-device', 'pci-testdev,bus=pcie.0,addr=0x9,membar=256M,membar-backed=on',
                         '-qmp', 'stdio'])
        self.assertEqual(board.command(source), expected)
        self.assertEqual(tuple(source), nvme_topology._MEDIA)
        for bad in (expected, tuple(source), list(nvme_topology._BOOT), source + ['-S']):
            self.assertRaises(ValueError, board.command, bad)
        for i in range(len(source)):
            bad = source.copy()
            bad[i] = str(source[i]) + '!'
            self.assertRaises(ValueError, board.command, bad)

    def test_threads(self):
        paths = [f'/machine/cpu[{i}]' for i in range(16)]
        cpus = [{'cpu-index': i, 'qom-path': path, 'target': 'x86_64',
                 'props': {'socket-id': 0, 'thread-id': 0, 'core-id': i}}
                for i, path in enumerate(paths)]
        self.assertEqual(board.threads(cpus[::-1]), paths)
        for bad in (tuple(cpus), cpus[:-1], cpus + cpus[:1], [None] + cpus[1:]):
            self.assertRaises(ValueError, board.threads, bad)
        for key, values in {'cpu-index': [False, 1, 16, -1], 'target': ['i386', None],
                            'qom-path': ['', paths[1], 1], 'props': [None, {}],
                            'socket-id': [False, 1], 'thread-id': [False, 1],
                            'core-id': [False, 1, 0.0]}.items():
            for value in values:
                bad = deepcopy(cpus)
                record = bad[0] if key in bad[0] else bad[0]['props']
                record[key] = value
                self.assertRaises(ValueError, board.threads, bad)

    def test_panel(self):
        bar = dict(bar=2, address=512 << 30, size=256 << 20, type='memory',
                   prefetch=True, mem_type_64=True)
        dev = dict(bus=0, slot=9, function=0, id=dict(vendor=6966, device=5),
                   class_info={'class': 255}, regions=[bar])
        buses = [dict(bus=0, devices=[dev])]
        self.assertEqual(board.device(buses), bar)
        self.assertRaises(ValueError, padded_panel.device, buses)
        for record, changes in [(bar, dict(prefetch=1, mem_type_64=1, address=1 << 31,
                                           size=float(256 << 20), bar=2.0)),
                                (dev, dict(slot=8, function=False, bus=1, regions=[bar, bar])),
                                (buses[0], dict(bus=False, devices=[dev, dev]))]:
            for key, value in changes.items():
                old = record[key]
                record[key] = value
                self.assertRaises(ValueError, board.device, buses)
                record[key] = old
        self.assertRaises(ValueError, board.device, buses * 2)
        bar['size'] = 32 << 20
        self.assertEqual(padded_panel.device(buses), bar)
        self.assertRaises(ValueError, board.device, buses)


if __name__ == '__main__':
    unittest.main()
