"""Local QEMU acceptance tests. Requires the built .lake/serverless/paired.elf."""
from collections import Counter
import json
import os
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import paired
from isolation import command

IMAGE = paired.ROOT / '.lake/serverless/paired.elf'


def inventory(argv, directory):
    # Paused before firmware executes. Give the private stdio pipes to QMP
    # instead of the UART. No listening socket or monitor in the runner.
    args = argv.copy()
    args[args.index('-serial') + 1] = 'null'
    args += ['-S', '-qmp', 'stdio']
    requests = [
        {'execute': 'qmp_capabilities'},
        {'execute': 'query-cpus-fast'},
        {'execute': 'query-block'},
        {'execute': 'human-monitor-command', 'arguments': {'command-line': 'info network'}},
        {'execute': 'human-monitor-command', 'arguments': {'command-line': 'info qtree'}},
        {'execute': 'quit'},
    ]
    result = subprocess.run(args, cwd=directory, capture_output=True, text=True,
                            input=''.join(json.dumps(r) + '\n' for r in requests),
                            timeout=10, check=True)
    replies = [json.loads(line) for line in result.stdout.splitlines()]
    _, cpus, blocks, network, tree, _ = [r['return'] for r in replies if 'return' in r]
    return cpus, blocks, network, tree


class Isolation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = tmp.name

    def test_paired(self):
        # The checked inventory must correspond to the real launcher.
        bounded = paired.bounded
        launches = []

        def launch(argv, timeout, directory, *, vm=False, image_fd=-1):
            if vm:
                self.assertEqual(argv[-2:], ['-kernel', f'/proc/self/fd/{image_fd}'])
                self.assertEqual(argv, command(argv[-1]))
                launches.append(argv)
            return bounded(argv, timeout, self.directory, vm=vm, image_fd=image_fd)

        with patch.object(paired, 'bounded', launch), patch.dict(os.environ, TMPDIR=self.directory):
            paired.checks(IMAGE)
        self.assertEqual(len(launches), 10)

    def check_inventory(self, argv, *, kvm=False):
        cpus, blocks, network, tree = inventory(argv, self.directory)
        self.assertEqual(len(cpus), 1, 'CPU count')
        self.assertEqual(blocks, [], 'block device')
        self.assertEqual(network.strip(), '', 'network interface')
        self.assertEqual(re.findall(r'dma_enabled = (\w+)', tree), ['false'], 'firmware DMA')
        # Exact counts also reject devices nested under any virtio transport.
        devices = Counter(re.findall(r'^\s*dev: ([^,]+),', tree, re.M))
        expected = Counter({
            'virtio-mmio': 8, 'ioapic': 1, 'isabus-bridge': 1, 'isa-debug-exit': 1,
            'isa-pit': 1, 'isa-i8259': 2, 'isa-serial': 1, 'fw_cfg_io': 1,
        })
        if kvm:
            expected['kvmclock'] = 1
        self.assertEqual(devices, expected, 'device tree')

    def test_inventory(self):
        argv = command(IMAGE)
        for flag, value in [('-cpu', 'qemu64,-apic'), ('-smp', '1'), ('-nic', 'none'), ('-monitor', 'none'),
                            ('-serial', 'stdio'), ('-accel', 'tcg')]:
            self.assertEqual(argv.count(flag), 1)
            self.assertEqual(argv[argv.index(flag) + 1], value)
        self.assertIn('-nodefaults', argv)
        self.assertIn('-no-user-config', argv)
        self.assertNotIn('-qmp', argv)
        self.check_inventory(argv)

    def test_live_mutants(self):
        two = command(IMAGE)
        two[two.index('-smp') + 1] = '2'
        dma = command(IMAGE)
        dma[dma.index('-global') + 1] = 'fw_cfg_io.dma_enabled=on'
        # No host networking or disk: unattached NIC and a null backend.
        for reason, argv in [
            ('CPU count', two), ('firmware DMA', dma),
            ('network interface', command(IMAGE) + ['-device', 'virtio-net-device']),
            ('block device', command(IMAGE) + ['-drive', 'if=none,id=d,file=null-co://,format=raw',
                                               '-device', 'virtio-blk-device,drive=d']),
            ('device tree', command(IMAGE) + ['-device', 'virtio-balloon-device']),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(AssertionError, reason):
                self.check_inventory(argv)


if __name__ == '__main__':
    unittest.main()
