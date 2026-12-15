"""Local QEMU acceptance tests. Requires the built .lake/serverless/paired.elf."""
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import paired
import tcg_inventory
from isolation import command

IMAGE = paired.ROOT / '.lake/serverless/paired.elf'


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
                elf = f'/proc/self/fd/{image_fd}'
                self.assertEqual(argv, command(elf))
                launches.append(tcg_inventory.check_argv(argv, elf))
            return bounded(argv, timeout, self.directory, vm=vm, image_fd=image_fd)

        with patch.object(paired, 'bounded', launch), patch.dict(os.environ, TMPDIR=self.directory):
            paired.checks(IMAGE)
        self.assertEqual(len(launches), 10)

    def check_inventory(self, argv, *, kvm=False):
        # Also called by kvm_accept.py, which changes the accelerator and icount.
        tcg_inventory.check_paused(argv, self.directory, kvm=kvm)

    def test_inventory(self):
        argv = command(IMAGE)
        paused = argv.copy()
        paused[paused.index('-serial') + 1] = 'null'
        run = subprocess.run

        def probe(args, **kwargs):
            self.assertEqual(args, paused + ['-S', '-qmp', 'stdio'])
            self.assertNotIn('"cont"', kwargs['input'])
            return run(args, **kwargs)

        with patch('tcg_inventory.subprocess.run', side_effect=probe) as observed:
            tcg_inventory.check_inventory(argv, IMAGE, directory=self.directory)
        observed.assert_called_once()
        self.assertEqual(argv, command(IMAGE))  # Probe changes only its private copy.

    def test_argv_drift(self):
        argv = command(IMAGE)
        # Refuse substitutions (including the kernel), omissions, and extras
        # before even the paused probe can start a changed command.
        with patch('tcg_inventory.subprocess.run') as run:
            for i, arg in enumerate(argv):
                altered = argv.copy()
                altered[i] = arg + '.changed'
                with self.subTest(index=i), self.assertRaisesRegex(ValueError, 'TCG argv'):
                    tcg_inventory.check_inventory(altered, IMAGE)
            for altered in [argv[1:], argv[:-2], argv + ['-smp', '1'], argv + ['-qmp', 'stdio']]:
                with self.subTest(argv=altered), self.assertRaisesRegex(ValueError, 'TCG argv'):
                    tcg_inventory.check_inventory(altered, IMAGE)
            run.assert_not_called()

    def test_live_mutants(self):
        base = tcg_inventory.check_argv(command(IMAGE), IMAGE)
        two = base.copy()
        two[two.index('-smp') + 1] = '2'
        ram = base.copy()
        ram[ram.index('-m') + 1] = '64M'
        dma = base.copy()
        dma[dma.index('-global') + 1] = 'fw_cfg_io.dma_enabled=on'
        # No host networking or disk: unattached NIC and a null backend.
        for reason, argv in [
            ('CPU count', two), ('memory size', ram), ('firmware DMA', dma),
            ('network interface', base + ['-device', 'virtio-net-device']),
            ('block device', base + ['-drive', 'if=none,id=d,file=null-co://,format=raw',
                                     '-device', 'virtio-blk-device,drive=d']),
            ('device tree', base + ['-device', 'virtio-balloon-device']),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.check_inventory(argv)


if __name__ == '__main__':
    unittest.main()
