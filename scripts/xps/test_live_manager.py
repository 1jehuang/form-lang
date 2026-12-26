import json
import unittest

if __package__:
    from . import compare
else:
    import compare


KEY = 'ab' * 16
FILES = b'FORM FILES ' + KEY.encode() + b' 700:600:400:440:550\n'
HEADER = b'running in system mode\nReached target Form control target.\n' + FILES
LIVE = b'FORM LIVE 42 5.03 36.03 ' + KEY.encode() + b' form-peer.service ActiveState=inactive\n'
TAIL = (b'FORM PID1 ROOT ' + KEY.encode() + b'\nFORM PID1 CMD ' +
        compare.boot_volume.root_options().encode() +
        b'\nFORM PID1 BUS Id=form-check.target\nActiveState=active\n'
        b'FORM PID1 JOB active 47 inactive 50 1/3 1/3 64:64 64:64\n'
        b'FORM PID1 TARGET 42\nFORM CONTROL DONE\n')


class LiveManager(unittest.TestCase):
    def test_insert(self):
        elf = b'\x7fELF test'
        files = compare.init_files({'/bin/sh': elf, compare.arch_userspace.LOADER: elf,
                                    compare.arch_userspace.SYSTEMD: elf})
        result = compare.system_tree(files, KEY)['/etc/form-control.sh']
        self.assertNotIn(b'FORM LIVE', files['/etc/form-control.sh'])
        self.assertEqual(result.count(b'FORM LIVE'), 1)
        self.assertLess(result.index(b' stop "$peer"'), result.index(b'FORM LIVE'))
        self.assertLess(result.index(b'FORM LIVE'), result.index(b'FORM PID1 ROOT'))
        parts = result.split(b'< /proc/uptime')
        self.assertEqual(len(parts), 3)
        self.assertIn(b'/usr/bin/sleep 31 || exit 1\nlate=$(/usr/bin/systemctl --system '
                      b'--no-pager --no-ask-password show --property=ActiveState "$peer")', parts[1])
        self.assertIn(b'[ "$late" = ActiveState=inactive ] || exit 1', parts[1])
        self.assertIn(b'"$$" "$before" "$after" "$marker" "$peer" "$late"', parts[2])

    def test_service(self):
        for fsid in (None, '12345678-1234-1234-1234-123456789abc'):
            data = (HEADER + LIVE + TAIL).replace(compare.boot_volume.root_options().encode(),
                                                compare.boot_volume.root_options(fsid).encode())
            data = data.replace(b'\n', b'\r\n')
            self.assertTrue(compare.service(data, challenge=KEY, fsid=fsid))
            self.assertEqual(json.loads(json.dumps(compare.live_service(data, KEY, fsid=fsid))),
                             dict(before_cs=503, after_cs=3603, pid=42, challenge=KEY,
                                  unit='form-peer.service', reply='ActiveState=inactive'))

            wrong = None if fsid else '12345678-1234-1234-1234-123456789abc'
            with self.assertRaises(ValueError):
                compare.live_service(data, KEY, fsid=wrong)

    def test_bad_files(self):
        for text in (b'', FILES * 2, FILES.replace(b'600', b'644'),
                     FILES.replace(KEY.encode(), b'a' * 32)):
            with self.assertRaises(ValueError):
                compare.live_service(HEADER.replace(FILES, text) + LIVE + TAIL, KEY)

    def test_rejections(self):
        bad = [LIVE.replace(b'36.03', stamp) for stamp in
               (b'36.02', b'35.03', b'4.00', b'036.03', b'36.030', b'-36.03', b'9'*30)]
        styled = LIVE.replace(b'LIVE', b'L\x1b[32mIVE')
        bad.extend([b'', LIVE * 2, styled, styled + LIVE, LIVE.replace(b'42', b'47'),
                    LIVE.replace(KEY.encode(), b'a'*32), LIVE.replace(b'inactive', b'active'),
                    LIVE.replace(b'peer', b'other'), LIVE + b'noise\n'])
        inputs = [HEADER + line + TAIL for line in bad]
        inputs.extend([LIVE + HEADER + TAIL, HEADER + TAIL + LIVE,
                       HEADER + LIVE + TAIL.replace(b'47', b'50')])
        for data in inputs:
            with self.subTest(data=data), self.assertRaises(ValueError):
                compare.live_service(data, KEY)


if __name__ == '__main__':
    unittest.main()
