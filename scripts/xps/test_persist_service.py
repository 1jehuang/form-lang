import unittest

if __package__:
    from . import compare, persist_service as store, test_live_manager as live
else:
    import compare
    import persist_service as store
    import test_live_manager as live


class Persistence(unittest.TestCase):
    def test_script(self):
        elf = b'\x7fELF fixture'
        files = compare.init_files({'/bin/sh': elf, compare.arch_userspace.LOADER: elf,
                                    compare.arch_userspace.SYSTEMD: elf})
        before = compare.system_tree(files, live.KEY)['/etc/form-control.sh']
        at = before.index(b"IFS=' ' read -r before")
        for writing in (True, False):
            result = store.script(before, writing)
            self.assertTrue(result.startswith(before[:at]))
            self.assertTrue(result.endswith(before[at:]))
            block = result[at:at + len(result) - len(before)]
            absent, source = b'/persist/token', b'/etc/persist-challenge'
            if not writing:
                absent, source = source, absent
            self.assertIn(b'[ ! -e ' + absent + b' ]', block)
            self.assertIn(b'} < ' + source + b' || exit 1', block)
            self.assertEqual(block.count(b'/dev/console'), 1)
            steps = [b'IFS= read -r store_token', b'${#store_token}', b'[!0123456789abcdef]']
            writes = [b'umask 022', b'> /persist/token || exit 1', b'/usr/bin/sync /persist/token || exit 1']
            if writing:
                steps.extend(writes)
            else:
                for write in writes:
                    self.assertNotIn(write, block)
            steps.append(b'FORM STORE SAVED' if writing else b'FORM STORE FOUND')
            indices = list(map(block.index, steps))
            self.assertEqual(indices, sorted(indices))
            for bad in (before[:at], before * 2, result):
                with self.assertRaises(ValueError):
                    store.script(bad, writing)

    def test_receipt(self):
        token = 'cd' * 16
        for writing, tag in ((True, b'SAVED'), (False, b'FOUND')):
            line = b'FORM STORE ' + tag + b' ' + token.encode() + b'\n'
            trace = live.HEADER + line + live.LIVE + live.TAIL
            for data in (trace, trace.replace(b'\n', b'\r\n')):
                self.assertIsNone(store.check(data, token, writing))
                self.assertEqual(compare.live_service(data, live.KEY)['pid'], 42)
            for bad in (live.KEY, token.upper(), token + '\n', token[:-1], None):
                with self.assertRaises(ValueError):
                    store.check(trace, bad, writing)
            with self.assertRaises(ValueError):
                store.check(trace, token, not writing)
            styled = line.replace(b'STORE', b'ST\x1b[32mORE')
            for bad in (b'', line * 2, styled, styled + line, b'x' + line, line[:-1] + b' \n'):
                with self.assertRaises(ValueError):
                    store.check(trace.replace(line, bad), token, writing)
            for data in (line + live.HEADER + live.LIVE + live.TAIL,
                         live.HEADER + live.LIVE + line + live.TAIL,
                         live.HEADER + line + live.LIVE, live.HEADER + line + live.TAIL):
                with self.assertRaises(ValueError):
                    store.check(data, token, writing)


if __name__ == '__main__':
    unittest.main()
