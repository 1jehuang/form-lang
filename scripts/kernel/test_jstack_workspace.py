"""Stock Jstack Waybar daemon against a private Niri event stream."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from test_distro_boot import ENV, KERNEL, archive, base_tree, copy_elf
from test_niri_image import PYTHON, python_files

BAR = Path('/usr/lib/jstack/waybar/niri-workspaces')
JOB = r'''
import json, os, select, socket, subprocess, sys
if sys.argv[1] == 'guest':
    os.chdir('/tmp')
env = dict(PATH='/usr/bin', LC_ALL='C', HOME=os.getcwd(), NIRI_SOCKET=os.getcwd()+'/ipc')
spaces = [dict(id=i+10, idx=i, name=str(i), output='TEST', is_active=i==1,
               is_focused=i==1, is_urgent=False, active_window_id=i+40) for i in (1,2)]
windows = [dict(id=i+40, app_id=app, title=app, workspace_id=i+10, pid=100+i,
                is_focused=i==1, is_floating=False, is_urgent=False,
                layout=dict(pos_in_scrolling_layout=[1,1], tile_size=[800,600],
                            window_size=[800,600], tile_pos_in_workspace_view=[0,0],
                            window_offset_in_tile=[0,0]), focus_timestamp=None)
           for i, app in enumerate(('Spotify', 'Editor'), 1)]
with socket.socket(socket.AF_UNIX) as server:
    server.bind(env['NIRI_SOCKET'])
    server.listen(1)
    server.settimeout(5)
    with subprocess.Popen([sys.argv[2]], env=env, stdout=subprocess.PIPE) as bar:
        try:
            with server.accept()[0] as peer:
                peer.settimeout(5)
                with peer.makefile('rb') as stream:
                    request = stream.readline(128)
                assert request == b'"EventStream"\n', request
                def send(msg):
                    peer.sendall((json.dumps(msg)+'\n').encode())

                def frame():
                    assert select.select([bar.stdout], [], [], 5)[0], 'missing frame'
                    print(json.dumps(json.loads(bar.stdout.readline(4096)), sort_keys=True))

                send(dict(Ok='Handled'))
                send(dict(WorkspacesChanged=dict(workspaces=spaces)))
                send(dict(WindowsChanged=dict(windows=windows)))
                frame()
                send(dict(WorkspaceActivated=dict(id=12, focused=True)))
                frame()
                # EOF would trigger a reconnect. Reap while the stream is still open.
                bar.kill()
                assert bar.wait(5) == -9
        finally:
            if bar.poll() is None:
                bar.kill()
'''
EXPECTED = [
    "<span color='#cccccc'>1</span> <span color='#666666'>█</span>  <span color='#5b5b5b'>▌</span>",
    "<span color='#5b5b5b'>█</span>  <span color='#cccccc'>2</span> <span color='#666666'>|</span>",
]


def stage(work):
    root = work / 'root'
    root.mkdir()
    base_tree(root, ('python3',))
    python_files(root)
    (root / BAR.parent.relative_to('/')).mkdir(parents=True)
    copy_elf(root, BAR)
    image = work / 'bar.cpio'
    archive(root, image)
    return [KERNEL, '--kvm', '--memory', '1024', '--wall-ms', '30000', '--initramfs', image, '--']


class JstackWorkspace(unittest.TestCase):
    def run_case(self, guest):
        import json
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            args = stage(Path(tmp)) if guest else []
            args += [PYTHON, '-IBSu', '-c', JOB, 'guest' if guest else 'native', BAR]
            result = subprocess.run(args, env=ENV, cwd=tmp, stdin=subprocess.DEVNULL,
                                    capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual([json.loads(line) for line in result.stdout.splitlines()],
                             [dict(text=text, tooltip='1: 1 windows\n2: 1 windows') for text in EXPECTED])

    def test_native(self):
        self.run_case(False)

    def test_guest(self):
        self.run_case(True)


if __name__ == '__main__':
    unittest.main()
