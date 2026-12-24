"""Installed Waybar producer on synthetic sysfs and a noninteractive Fish CLI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, archive, base_tree, copy_elf

STATUS = Path('/usr/lib/jstack/waybar/battery-status')
END = b'\nForm Kernel: exit 0x0 \n'


def snapshot(root, capacity, state, online):
    # No rate counters: the time estimate must explicitly be unavailable.
    for device, fields in {
        'BAT0': dict(type='Battery', present=1, capacity=capacity, status=state),
        'AC': dict(type='Mains', online=online),
    }.items():
        directory = root / 'sys/class/power_supply' / device
        directory.mkdir(parents=True, exist_ok=True)
        for name, value in fields.items():
            (directory / name).write_text(f'{value}\n')


class JstackStatus(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root = self.base / 'root'
        self.root.mkdir()

    def boot(self, image, backend, *argv):
        result = subprocess.run([KERNEL, backend, '--report', '--memory', '512',
                                 '--initramfs', image, '--', *argv], cwd=self.base,
                                env=ENV, input=b'', capture_output=True, timeout=600)
        self.assertEqual((result.returncode, result.stderr), (0, b''), result)
        self.assertTrue(result.stdout.startswith(BANNER) and result.stdout.endswith(END), result)
        return result.stdout[len(BANNER):-len(END)]

    def test_battery(self):
        base_tree(self.root, ('bash',))
        (self.root / STATUS.parent.relative_to('/')).mkdir(parents=True)
        copy_elf(self.root, STATUS)
        for capacity, state, online, label in [(83, 'Discharging', 0, 'Time remaining'),
                                               (46, 'Charging', 1, 'Time until full')]:
            snapshot(self.root, capacity, state, online)
            image = self.base / f'{state}.cpio'
            archive(self.root, image)
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend, state=state):
                    raw = self.boot(image, backend, str(STATUS))
                    self.assertEqual(raw.count(b'\n'), 1, raw)
                    self.assertTrue(raw.endswith(b'\n'), raw)
                    row = json.loads(raw.decode())
                    self.assertEqual(set(row), {'text', 'tooltip', 'class'})
                    self.assertEqual(row['tooltip'], f'Battery: {capacity}%\n{label}: n/a')
                    self.assertRegex(row['text'], rf'(?<!\d){capacity}%')
                    self.assertIsInstance(row['class'], str)
                    self.assertNotIn(row['class'], ('', 'disconnected'))

    def test_fish(self):
        reference = fish_control(self.base)
        self.assertEqual((reference.returncode, reference.stdout, reference.stderr),
                         (0, b'ALPHA\nTWO WORDS\n' + 'λ:42:2\n'.encode(), b''))
        base_tree(self.root, ('bash', 'env', 'fish', 'tr'))
        image = self.base / 'fish.cpio'
        archive(self.root, image)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.assertEqual(self.boot(image, backend, '/usr/bin/env', '-i', 'HOME=/tmp',
                                           'PATH=/usr/bin', 'LC_ALL=C', *FISH), reference.stdout)


FISH = ['/usr/bin/fish', '--no-config', '-c', r'''
set words alpha 'two words'
printf '%s\n' $words | /usr/bin/tr a-z A-Z
string match -q -v 0 $pipestatus; and exit 71
set answer (math '6 * 7')
printf '%s:%d:%d\n' λ $answer (count $words)
''']


def fish_control(home):
    return subprocess.run(FISH, cwd=home, env=dict(ENV, HOME=str(home)),
                          input=b'', capture_output=True, timeout=10)


if __name__ == '__main__':
    unittest.main()
