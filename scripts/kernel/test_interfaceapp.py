"""Unmodified iproute2 over guest-only rtnetlink, with a Linux loopback oracle."""
import copy
import json
import subprocess
import unittest


IP = '/usr/bin/ip'
LINK = (IP, '-j', 'link', 'show')
ADDRESS = (IP, '-j', '-4', 'address', 'show')


class InterfaceApp(unittest.TestCase):
    def inspect(self, records, command, guest=False):
        self.assertIsInstance(records, list)
        if guest:
            self.assertEqual(len(records), 1, 'only the private loopback may be visible')
        lo = [r for r in records if r['ifname'] == 'lo']
        self.assertEqual(len(lo), 1)
        row = lo[0]
        self.assertEqual((row['ifindex'], row['mtu']), (1, 65536))
        self.assertEqual(set(row['flags']), {'LOOPBACK', 'UP', 'LOWER_UP'})
        if command == LINK:
            self.assertEqual(row['link_type'], 'loopback')
            self.assertEqual(row['address'], '00:00:00:00:00:00')
            self.assertEqual(row['broadcast'], row['address'])
            return row['link_type'], row['address']
        addresses = row['addr_info']
        if guest:
            self.assertEqual(len(addresses), 1)
        # Ignore additional aliases installed on a developer's Linux machine.
        main = [a for a in addresses if a['local'] == '127.0.0.1']
        self.assertEqual(len(main), 1)
        actual = tuple(main[0][k] for k in ('family', 'local', 'prefixlen', 'scope', 'label'))
        self.assertEqual(actual, ('inet', '127.0.0.1', 8, 'host', 'lo'))
        return actual

    def native(self, command):
        raw = subprocess.check_output(command, stdin=subprocess.DEVNULL, timeout=15)
        return [r for r in json.loads(raw) if r['ifname'] == 'lo']

    def test_native(self):
        for command in (LINK, ADDRESS):
            self.inspect(self.native(command), command)

    def test_wrong_link(self):
        data = self.native(ADDRESS)
        altered = copy.deepcopy(data)
        altered[0]['ifindex'] = 2
        with self.assertRaises(AssertionError):
            self.inspect(altered, ADDRESS)
        with self.assertRaises(AssertionError):
            self.inspect(data + [{'ifname': 'other'}], ADDRESS, True)
        for addr in data[0]['addr_info']:
            addr['prefixlen'] = 16
        with self.assertRaises(AssertionError):
            self.inspect(data, ADDRESS)

    def test_guest(self):
        import test_machine
        banner = test_machine.FormKernel.banner.decode()
        for backend in ('--kvm', '--tcg'):
            app = test_machine.FormApplications()
            self.addCleanup(app.doCleanups)
            app.setUp()
            app.args[1:] = [backend, '--report', '--memory', '256']
            app.elf(IP)
            for cmd in (LINK, ADDRESS):
                with self.subTest(command=cmd, backend=backend):
                    expected = self.inspect(self.native(cmd), cmd)
                    output = app.launch(*cmd)
                    self.assertTrue(output.startswith(banner))
                    records = json.loads(output.removeprefix(banner))
                    self.assertEqual(self.inspect(records, cmd, True), expected)


if __name__ == '__main__':
    unittest.main()
