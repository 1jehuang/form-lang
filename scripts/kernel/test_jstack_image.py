"""Exercise the distribution's Jcode entry symlink, both launchers and bundled ELF.

The archive contains no user home, credentials, model, code checkout or host
mount. The tool protocol runs against the byte-checked loopback fixture.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from test_distro_boot import ENV, KERNEL, archive, base_tree, copy_elf, copy_public
import test_machine

HERE = Path(__file__).resolve().parent
PACKAGE = Path('/usr/lib/jstack/agent')
LAUNCHER = Path('/usr/bin/jcode')
TOOLS = ('bash', 'env', 'cat', 'readlink', 'dirname', 'as', 'ld')


def stage_bundle(root):
    base_tree(root, TOOLS)
    dst = root / PACKAGE.relative_to('/')
    dst.mkdir(parents=True)
    for name in ('jcode', 'jcode-bundled'):
        copy_public(PACKAGE / name, dst / name)
    copy_elf(root, PACKAGE / 'jcode-linux-x86_64.bin')
    if LAUNCHER.resolve(strict=True) != PACKAGE / 'jcode':
        raise ValueError('expected the installed Jstack launcher')
    (root / 'usr/bin/jcode').symlink_to(os.readlink(LAUNCHER))
    (root / 'etc').mkdir()
    (root / 'etc/hosts').write_text('127.0.0.1 localhost\n')
    (root / 'etc/nsswitch.conf').write_text('hosts: files\n')
    shutil.copy(HERE.parents[1] / 'form', root / 'usr/bin/form')
    shutil.copy(KERNEL.with_name('ToolService'), root / 'srv')
    shutil.copy(HERE / 'Probe.form', root / 'probe.form')
    return root / 'probe.form'


class JstackImage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.root = cls.work / 'root'
        cls.root.mkdir()
        cls.probe = stage_bundle(cls.root)
        cls.good = cls.work / 'stack.cpio'
        archive(cls.root, cls.good)

    def launch(self, image, *args, volume=None):
        cmd = [KERNEL, '--kvm', '--memory', '2048', '--wall-ms', '30000', '--initramfs', image]
        if volume is not None:
            cmd.extend(['--volume', volume])
        home = '/tmp' if volume is None else '/persist'
        for value in ['HOME=' + home, 'JCODE_NO_TELEMETRY=1', 'JCODE_NO_UPDATE=1', 'TERM=dumb',
                      'LANG=C', 'PATH=/usr/bin:/bin', 'LMSTUDIO_BASE_URL=http://127.0.0.1:1234/v1',
                      'LMSTUDIO_API_BASE=http://127.0.0.1:1234/v1']:
            cmd.extend(['--env', value])
        return subprocess.run([*cmd, '--', *args], cwd=self.work, env=ENV,
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=60)

    def test_memory(self):
        stamp = '2026-12-17T12:00:00Z'
        item = dict(access_count=0, category='fact', content='Form Kernel image test',
                    created_at=stamp, id='form-image', scope='global', tags=['offline'], updated_at=stamp)
        # Only /persist crosses VM boundaries. The import file in /tmp and
        # the original root image cannot supply the second boot's result.
        volume = self.work / 'state'
        volume.mkdir(mode=0o700)
        script = (f"echo '{json.dumps([item])}' > /tmp/in\n"
                  '/usr/bin/jcode memory import --scope global /tmp/in')
        p = self.launch(self.good, '/bin/sh', '-ec', script, volume=volume)
        self.assertEqual(p.returncode, 0, p.stderr[-500:])
        self.assertIn(b'Imported 1 memories (0 skipped)', p.stdout.splitlines())
        reopen = ('test ! -e /tmp/in\n/usr/bin/jcode memory stats\n'
                  '/usr/bin/jcode memory export /tmp/out\ncat /tmp/out')
        p = self.launch(self.good, '/bin/sh', '-ec', reopen, volume=volume)
        self.assertEqual(p.returncode, 0, p.stderr[-500:])
        log, marker, data = p.stdout.partition(b'\nExported 1 memories to /tmp/out\n')
        self.assertTrue(marker, log[-500:])
        self.assertIn(b'  Global memories:  1', log.splitlines())
        entries = json.loads(data)
        self.assertEqual(len(entries), 1)
        for name in ('category', 'id', 'content', 'tags'):
            self.assertEqual(entries[0][name], item[name])

        saved = (volume / 'form.volume').read_bytes()
        p = self.launch(self.good, '/bin/sh', '-ec', 'test ! -e /persist; /usr/bin/jcode memory stats')
        self.assertEqual(p.returncode, 0, p.stderr[-500:])
        self.assertIn(b'  Global memories:  0', p.stdout.splitlines())
        self.assertEqual((volume / 'form.volume').read_bytes(), saved)

    def test_tool(self):
        # jstack-agent 0.81.4 predates --no-serverless and labels its
        # OpenAI-compatible backend 'openrouter' even for a local LM Studio
        # endpoint. The service must still receive the exact tool result.
        help_run = self.launch(self.good, '/usr/bin/jcode', 'run', '--help')
        self.assertEqual(help_run.returncode, 0, help_run.stderr[-500:])
        self.assertIn(b'--provider', help_run.stdout)
        script = test_machine.FormApplications.TOOL_JOB
        provider = 'lmstudio'
        if b'--no-serverless' not in help_run.stdout:
            script = script.replace(' --no-serverless', '')
            provider = 'openrouter'
        p = self.launch(self.good, '/bin/sh', '-ec', script)
        self.assertEqual(p.returncode, 0, p.stderr[-500:])
        self.assertEqual(p.stderr, b'')
        turn = json.loads(p.stdout)
        self.assertTrue(turn['session_id'])
        self.assertEqual((turn['provider'], turn['model'], turn['text']),
                         (provider, 'local', 'FORM GUEST'))
        # A successful command with different output must not earn a reply.
        bad = self.work / 'wrong.cpio'
        source = self.probe.read_bytes()
        self.assertEqual(source.count(b'FORM PROBE PASS'), 1)
        self.probe.write_bytes(source.replace(b'FORM PROBE PASS', b'FORM PROBE MISS'))
        archive(self.root, bad)
        p = self.launch(bad, '/bin/sh', '-ec', script)
        self.assertEqual(p.returncode, 71, p.stderr[-500:])
        self.assertNotIn(b'FORM GUEST', p.stdout)


if __name__ == '__main__':
    unittest.main()
