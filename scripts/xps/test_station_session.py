import unittest
from unittest.mock import patch

if __package__:
    from . import compare, console_edit, station_session as station, test_live_manager as live
else:
    import compare
    import console_edit
    import station_session as station
    import test_live_manager as live


class Station(unittest.TestCase):
    def test_template(self):
        elf = b'\x7fELF fixture'
        files = compare.init_files({'/bin/sh': elf, compare.arch_userspace.LOADER: elf,
                                    compare.arch_userspace.SYSTEMD: elf})
        base = compare.system_tree(files, live.KEY)['/etc/form-control.sh']
        at = base.index(b"IFS=' ' read -r before")
        for writing in (True, False):
            result = station.script(base, writing)
            self.assertTrue(result.startswith(base[:at] + b'(\n' + console_edit.COMMAND.rsplit(b'echo FORM CONTROL', 1)[0]))
            self.assertTrue(result.endswith(b')\n' + base[at:]))
            self.assertEqual(result.count(b'FORM CONTROL DONE'), 1)
            self.assertNotIn(live.KEY.encode(), result)
            self.assertIn(b'[ ! -L /persist/input ]', result)
            if writing:
                parts = [b'[ ! -e /persist/input ]', b'umask 022', b' > /persist/input || exit 1',
                         b'/usr/bin/sync /persist/input || exit 1', b'FORM DESK SAVED']
                self.assertEqual(list(map(result.index, parts)), sorted(map(result.index, parts)))
            else:
                self.assertIn(b'[ -f /persist/input ]', result)
                self.assertIn(b"read -r -d '' -n 39 record < /persist/input", result)
                self.assertNotIn(b'> /persist/input', result)
                self.assertNotIn(b'/usr/bin/sync', result)
            for bad in (result, base + base, base.replace(b'before idle_time', b'changed')):
                self.assertRaises(ValueError, station.script, bad, writing)
        for bad in (console_edit.COMMAND * 2, console_edit.COMMAND + b' '):
            with patch.object(console_edit, 'COMMAND', bad):
                self.assertRaises(ValueError, station.script, base, True)

    def test_nano(self):
        elf = b'\x7fELF fixture'
        files = compare.init_files({'/bin/sh': elf, compare.arch_userspace.LOADER: elf,
                                    compare.arch_userspace.SYSTEMD: elf})
        base = compare.system_tree(files, live.KEY)['/etc/form-control.sh']
        first = station.script(base, True, nano=True)
        steps = [b'[ ! -e /persist/note ]', b' > /persist/input',
                 b'/usr/bin/nano --ignorercfiles --restricted --saveonexit /persist/note',
                 b' < /persist/note', b'FORM TTY WROTE', b'FORM TTY RESTORED',
                 b'[ -f /persist/note ]', b'FORM DESK SAVED', b'FORM CONTROL DONE']
        self.assertEqual(list(map(first.index, steps)), sorted(map(first.index, steps)))
        self.assertNotIn(b'/usr/bin/sync', first)
        self.assertNotIn(b'/tmp/note', first)
        self.assertNotIn(b'> /persist/note', first)
        second = station.script(base, False, nano=True)
        for command in (b'/usr/bin/nano', b'> /persist/', b'/usr/bin/sync'):
            self.assertNotIn(command, second)
        self.assertIn(b'FORM TTY EDIT', second)
        self.assertIn(b"-n 34 tag < /persist/input", second)
        self.assertIn(b"-n 6 note < /persist/note", second)
        self.assertLess(second.index(b' < /persist/note'), second.index(b'FORM DESK FOUND'))
        self.assertRaises(ValueError, station.script, base, True, nano=1)
        keys = object.__new__(station.console_nano.Prompt)
        keys._letters = 'abcd'
        token = live.KEY.encode() + b' abCd\n'
        trace = (live.HEADER + b'FORM TTY ARMED\nFORM TTY WROTE abCd\nFORM TTY RESTORED\n'
                 + b'FORM DESK SAVED ' + token + live.LIVE + live.TAIL)
        station.check(trace, keys, token, True)
        for bad in (trace.replace(b'WROTE', b'EDIT'), trace.replace(b'SAVED', b'FOUND'),
                    trace.replace(b'WROTE abCd', b'WROTE efGh')):
            self.assertRaises(ValueError, station.check, bad, keys, token, True)
        self.assertRaises(ValueError, station.check, trace, keys, token, False)

    def test_receipts(self):
        keys = object.__new__(console_edit.Prompt)
        keys._letters = 'abcd'
        for writing in (True, False):
            token = live.KEY.encode() + b' abCd\n' if writing else b'f' * 32 + b' efGh\n'
            rows = [live.HEADER, b'FORM TTY ARMED\n', b'FORM TTY EDIT abCd\n',
                    b'FORM TTY RESTORED\n', (b'FORM DESK SAVED ' if writing else b'FORM DESK FOUND ') + token,
                    live.LIVE, live.TAIL]
            trace = b''.join(rows)
            for data in (trace, trace.replace(b'\n', b'\r\n')):
                station.check(data, keys, token, writing)
            for i, row in enumerate(rows):
                if 0 < i < 6:
                    for replacement in (b'', row * 2, b'junk' + row, row.rstrip()):
                        bad = trace.replace(row, replacement)
                        self.assertRaises(ValueError, station.check, bad, keys, token, writing)
                if i:
                    previous = rows[i - 1]
                    swapped = trace.replace(previous + row, row + previous)
                    self.assertRaises(ValueError, station.check, swapped, keys, token, writing)
            for bad in (trace[:-1], trace + b'FORM \x1b[31mDESK', trace + b'FORM CONTROL',
                        trace.replace(b'EDIT abCd', b'EDIT efGh'), trace.replace(live.HEADER, b'')):
                self.assertRaises(ValueError, station.check, bad, keys, token, writing)
            for bad in (token[:-1], token + b'\n', token + b'inject\n', token[:-5] + b'$(x)\n', b'\0' + token):
                self.assertRaises(ValueError, station.check, trace.replace(token, bad), keys, bad, writing)
            self.assertRaises(ValueError, station.check, trace, keys, token, not writing)
            if writing:
                for bad in (token[:-5] + b'efGh\n', b'f' * 32 + token[32:]):
                    self.assertRaises(ValueError, station.check, trace.replace(token, bad), keys, bad, writing)
