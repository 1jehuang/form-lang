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

    def test_duplicate_fields_and_early_resume(self):
        tree = 'dma_enabled = false\n' + ''.join('dev: ' + name + ',\n' for name in
            ['virtio-mmio']*8 + ['ioapic', 'isabus-bridge', 'isa-debug-exit', 'isa-pit',
                                 'isa-i8259', 'isa-i8259', 'isa-serial', 'fw_cfg_io'])
        answers = [{}, {'running': False, 'status': 'prelaunch'}, {'enabled': False},
                   [{'cpu-index': 0}], [], '', tree, {'base-memory': 32 * 1024**2}]
        body = b''.join(json.dumps({'id': i, 'return': val}).encode()+b'\n'
                        for i, val in enumerate(answers))
        for extra in [b'', b'{"event":"RESUME"}\n', b'incomplete']:
            left, right = socket.socketpair()
            with left, right:
                right.settimeout(2)
                right.sendall(b'{"QMP":{}}\n'+body+extra)
                if extra:
                    with self.assertRaises(inventory.Refused):
                        inventory.admit(left, select.poll(), time.monotonic()+1, False)
                    left.close()
                else:
                    self.assertIsNone(inventory.admit(left, select.poll(), time.monotonic()+1, False))
                with right.makefile('rb') as replies:
                    sent = [json.loads(line)['execute'] for line in replies]
                self.assertEqual(sent.count('cont'), 0 if extra else 1)
        with self.assertRaises(inventory.Refused):
            json.loads('{"return":{"running":true,"running":false}}', object_pairs_hook=inventory.fields)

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
