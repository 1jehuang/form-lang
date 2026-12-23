"""Prepare a rootless OCI bundle and boot a standalone layer, not an OCI runtime."""
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

ENV = dict(HOME='.', TMPDIR='.', LC_ALL='C', PATH='/usr/bin:/bin')
PAYLOAD = b'#!/bin/sh\necho synthetic\n'


def job(payload=PAYLOAD):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w', format=tarfile.USTAR_FORMAT) as layer:
        tool = tarfile.TarInfo('tool')
        tool.mode, tool.size = 0o755, len(payload)
        layer.addfile(tool, io.BytesIO(payload))
        link = tarfile.TarInfo('entry')
        link.type, link.linkname = tarfile.SYMTYPE, 'tool'
        layer.addfile(link)
    # Three occupied blocks plus two end blocks, no record padding needed.
    encoded = ''.join('\\%03o' % b for b in buf.getvalue()[:5 * 512])
    return rf'''
/usr/bin/mkdir rootfs
printf '{encoded}' > layer.tar
/usr/bin/bsdtar --no-same-owner -xf layer.tar -C rootfs
test -f rootfs/tool
test -x rootfs/tool
test -L rootfs/entry
/usr/bin/readlink rootfs/entry
/usr/bin/cat rootfs/entry
/usr/bin/runc spec --rootless
/usr/bin/cat config.json
'''


class OciBundle(unittest.TestCase):
    def validate(self, output, uid, gid):
        prefix = 'tool\n' + PAYLOAD.decode()
        self.assertEqual(output[:len(prefix)], prefix, 'layer payload mismatch')
        config = json.loads(output[len(prefix):])
        self.assertTrue(config['ociVersion'])
        self.assertEqual(config['root'], {'path': 'rootfs', 'readonly': True})
        self.assertEqual(config['process']['args'], ['sh'])
        self.assertEqual(config['process']['cwd'], '/')
        linux = config['linux']
        self.assertIn({'type': 'user'}, linux['namespaces'])
        for key, host in [('uidMappings', uid), ('gidMappings', gid)]:
            self.assertEqual(linux[key], [dict(containerID=0, hostID=host, size=1)])
            # Compare the payload after verifying each caller identity.
            linux[key][0]['hostID'] = 0
        return config

    def native(self, payload=PAYLOAD):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job(payload)], cwd=work, env=ENV, timeout=15,
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, text=True)
        return self.validate(output, os.geteuid(), os.getegid())

    def test_native(self):
        self.native()

    def test_bad_payload(self):
        with self.assertRaisesRegex(AssertionError, 'layer payload mismatch'):
            self.native(b'#!/bin/sh\necho incorrect\n')

    def test_layer_to_live_program(self):
        """One VM unpacks a trusted flat layer. A second boots only its output."""
        from test_distro_boot import KERNEL, copy_elf
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            base = Path(work).resolve()
            root = base / 'image'
            (root / 'usr/lib').mkdir(parents=True)
            (root / 'usr/bin').mkdir()
            copy_elf(root, Path('/usr/bin/printf'))
            (root / 'lib64').symlink_to('usr/lib')
            (root / 'entry').symlink_to('usr/bin/printf')
            layer = base / 'root.tar'
            with tarfile.open(layer, 'w', format=tarfile.USTAR_FORMAT) as tar:
                for child in sorted(root.iterdir()):
                    tar.add(child, arcname=child.name)
            args = [r'%s:\000%s\n', 'from the layer', 'ok']
            expected = subprocess.check_output([root / 'entry', *args], cwd=base,
                                               env=ENV, timeout=10)
            self.assertEqual(expected, b'from the layer:\0ok\n')

            vm = [KERNEL, '--kvm', '--memory', '512']
            convert = [*vm, '--file', '/layer.tar', layer]
            for exe in ('bash', 'mkdir', 'bsdtar', 'find', 'cpio'):
                convert.extend(['--elf', '/usr/bin/' + exe, '/usr/bin/' + exe])
            job = '''
/usr/bin/mkdir /tmp/rootfs
cd /tmp/rootfs
/usr/bin/bsdtar --no-same-owner -xf /layer.tar
/usr/bin/find . -print0 | /usr/bin/cpio --null --quiet -o -H newc
'''
            image = base / 'export.cpio'
            with image.open('xb') as output:
                subprocess.run([*convert, '--', '/usr/bin/bash', '-eo', 'pipefail', '-c', job],
                               cwd=base, env=ENV, stdin=subprocess.DEVNULL, stdout=output,
                               check=True, timeout=45)
            run = [*vm, '--initramfs', image, '--']
            p = subprocess.run([*run, '/entry', *args], env=ENV, cwd=base, input=b'',
                               capture_output=True, timeout=20)
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, expected, b''))
            # The converter is installed on the host and in VM 1, not VM 2.
            absent = subprocess.run([*run, '/usr/bin/bsdtar', '--version'], env=ENV, cwd=base,
                                    input=b'', capture_output=True, timeout=20)
            self.assertEqual(absent.returncode, 126)

    def test_guest(self):
        import test_machine
        expected = self.native()
        app = test_machine.FormApplications()
        self.addCleanup(app.doCleanups)
        app.setUp()
        for tool in ('/bin/sh', '/usr/bin/mkdir', '/usr/bin/bsdtar',
                     '/usr/bin/readlink', '/usr/bin/cat', '/usr/bin/runc'):
            app.elf(tool)
        # Keep runc diagnostics on fd 2: --report merges them into the JSON.
        app.args.remove('--report')
        for name, value in ENV.items():
            app.args.extend(['--env', f'{name}={value}'])
        p = subprocess.run([*app.args, '--', '/bin/sh', '-ec', 'cd /tmp\n' + job()],
                           cwd=app.cwd, env=ENV, stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=30)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertRegex(p.stderr, r'^time="[^"\n]+" level=warning msg="statfs /sys/fs/cgroup: '
                                   r'no such file or directory; assuming cgroup v1"\n\Z')
        actual = self.validate(p.stdout, 1000, 1000)
        # Linux with cgroup v2 requests a cgroup namespace. Form has no
        # cgroup filesystem. Check the precise difference and all other data.
        cgroup = {'type': 'cgroup'}
        linux = expected['linux']['namespaces']
        self.assertEqual(linux.count(cgroup), int(Path('/sys/fs/cgroup/cgroup.controllers').exists()))
        self.assertNotIn(cgroup, actual['linux']['namespaces'])
        expected['linux']['namespaces'] = [ns for ns in linux if ns != cgroup]
        self.assertEqual(actual, expected)


if __name__ == '__main__':
    unittest.main()
