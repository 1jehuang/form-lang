"""Test the production prelaunch gate, not only a separate inventory VM."""
import json
import select
import socket
import time
import unittest
from unittest.mock import patch

import inventory
import paired
from isolation import command
from test_isolation import IMAGE


class LiveInventory(unittest.TestCase):
    def test_actual_guards(self):
        def change(flag, replacement):
            def build(elf):
                argv = command(elf)
                argv[argv.index(flag)+1] = replacement
                return argv
            return build

        for name, altered in [('extra CPU', change('-smp', '2')),
                              ('extra RAM', change('-m', '64M')),
                              ('firmware DMA', change('-global', 'fw_cfg_io.dma_enabled=on')),
                              ('NIC', lambda elf: command(elf)+['-device', 'virtio-net-device']),
                              ('disk', lambda elf: command(elf)+['-drive', 'if=none,id=d,file=null-co://,format=raw',
                                                               '-device', 'virtio-blk-device,drive=d']),
                              ('extra device', lambda elf: command(elf)+['-device', 'virtio-balloon-device'])]:
            with self.subTest(name=name), patch.object(paired, 'command', altered):
                with self.assertRaisesRegex(RuntimeError, 'inventory rejected'):
                    paired.boot(IMAGE, (41, b'\x01', 1), (0, b'\x02', 1))

    def test_no_continue_on_protocol_failure(self):
        for invalid in ({'id': 7, 'return': {}}, {'id': 0, 'error': {}}, {'event': 'RESUME'}):
            with self.subTest(invalid=invalid):
                host, peer = socket.socketpair()
                with host, peer:
                    peer.settimeout(2)
                    peer.sendall(b'{"QMP":{}}\n'+json.dumps(invalid).encode()+b'\n')
                    with self.assertRaises(inventory.Refused):
                        inventory.admit(host, select.poll(), time.monotonic()+1, False)
                    host.close()
                    self.assertEqual(json.loads(peer.recv(4096))['execute'], 'qmp_capabilities')
                    self.assertEqual(peer.recv(1), b'')

    def test_abort_during_greeting(self):
        host, peer = socket.socketpair()
        abort, client = socket.socketpair()
        with host, peer, abort, client:
            watch = select.poll()
            watch.register(abort, select.POLLIN)
            client.sendall(b'cancel')
            events = inventory.admit(host, watch, time.monotonic()+1, False)
            self.assertIn(abort.fileno(), events)
            host.close()
            self.assertEqual(peer.recv(1), b'')


if __name__ == '__main__':
    unittest.main()
