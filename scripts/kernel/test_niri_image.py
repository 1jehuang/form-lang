"""Stock Niri IPC client and dry-run policy, not a compositor test."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from test_distro_boot import ENV, KERNEL, archive, base_tree, copy_public

PYTHON = '/usr/bin/python3'
POLICY = Path('/usr/lib/jstack/scripts/organize-workspaces.py')
JOB = r'''
import json, os, socket, subprocess, sys
if sys.argv[1] == 'guest':
    os.chdir('/tmp')
env = dict(PATH='/usr/bin', HOME=os.getcwd(), LC_ALL='C', NIRI_SOCKET=os.getcwd()+'/ipc')
for gaps, code in [('8', 0), ('"bad"', 1)]:
    with open('config.kdl', 'w') as f:
        f.write('layout { gaps ' + gaps + '; }\n')
    p = subprocess.run(['/usr/bin/niri', 'validate', '-c', 'config.kdl'], env=env,
                       timeout=5, capture_output=True)
    assert p.returncode == code, p
    print('validate', code)
spaces = [dict(id=10+i, idx=i, name=str(i), output='TEST', is_active=i==1,
               is_focused=i==1, is_urgent=False, active_window_id=None) for i in (3,1,2)]
def window(i, app, ws):
    return dict(id=i, app_id=app, title=app, workspace_id=ws, pid=100+i,
                is_focused=False, is_floating=False, is_urgent=False,
                layout=dict(pos_in_scrolling_layout=[1,1], tile_size=[800,600],
                            window_size=[800,600], tile_pos_in_workspace_view=[0,0],
                            window_offset_in_tile=[0,0]), focus_timestamp=None)
with socket.socket(socket.AF_UNIX) as server:
    server.bind(env['NIRI_SOCKET'])
    server.listen(1)
    server.settimeout(6)
    for app in ('Spotify', 'Browser'):
        windows = [window(41, app, 11), window(42, 'Editor', 13)]
        cmd = ['/usr/bin/python3', '-IBS', sys.argv[2], '--dry-run']
        with subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE) as child:
            try:
                for kind, rows in [('Workspaces', spaces), ('Windows', windows)]:
                    with server.accept()[0] as peer:
                        peer.settimeout(3)
                        with peer.makefile('rb') as stream:
                            request = stream.readline(128)
                        assert request == (json.dumps(kind)+'\n').encode(), request
                        peer.sendall((json.dumps({'Ok': {kind: rows}})+'\n').encode())
                out, _ = child.communicate(timeout=6)
                assert child.returncode == 0, child.returncode
                print(app, out.decode(), sep='\n', end='')
            finally:
                if child.poll() is None:
                    child.kill()
'''
EXPECTED = '''validate 0
validate 1
Spotify
organize-workspaces: pin: window 41 (Spotify) -> workspace 3
organize-workspaces: balance: window 42 (Editor) -> workspace 1
Browser
organize-workspaces: balance: window 42 (Editor) -> workspace 2
'''


class NiriImage(unittest.TestCase):
    def run_case(self, guest):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            args = [PYTHON, '-IBSu', '-c', JOB, 'guest' if guest else 'native', POLICY]
            if guest:
                args = stage(work) + args
            result = subprocess.run(args, env=ENV, cwd=work, stdin=subprocess.DEVNULL,
                                    capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(result.stdout, EXPECTED)

    def test_native(self):
        self.run_case(False)

    def test_guest(self):
        self.run_case(True)


# Isolated CPython 3.14 imports, without optional compression or JSON accelerators.
MODULES = '''_colorize _opcode_metadata _py_warnings _weakrefset annotationlib argparse ast
collections/__init__ contextlib copy copyreg dataclasses dis encodings/__init__ encodings/aliases
encodings/utf_8 enum fnmatch functools gettext importlib/__init__ inspect json/__init__
json/decoder json/encoder json/scanner keyword linecache locale opcode operator os re/__init__
re/_casefix re/_compiler re/_constants re/_parser reprlib selectors shutil signal socket
subprocess threading token tokenize types typing warnings weakref'''


def python_files(root):
    lib = Path('/usr/lib/python3.14')
    sources = [lib / (name + '.py') for name in MODULES.split()]
    for name in ('_posixsubprocess', '_socket', 'fcntl', 'math', 'select'):
        ext, = (lib / 'lib-dynload').glob(name + '.cpython-314-*.so')
        sources.append(ext)
    for src in sources:
        if src.resolve(strict=True) != src or not src.is_file() or not src.stat().st_mode & 4:
            raise ValueError(src)
        dst = root / src.relative_to('/')
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())


def stage(work):
    root = work / 'root'
    root.mkdir()
    base_tree(root, ('python3', 'niri'))
    python_files(root)
    dst = root / POLICY.relative_to('/')
    dst.parent.mkdir(parents=True)
    copy_public(POLICY, dst)
    image = work / 'niri.cpio'
    archive(root, image)
    return [KERNEL, '--kvm', '--memory', '1024', '--wall-ms', '30000', '--initramfs', image, '--']


if __name__ == '__main__':
    unittest.main()
