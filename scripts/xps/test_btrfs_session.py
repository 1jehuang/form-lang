"""Unit controls via unittest. Run as a script for real Form and Linux TCG boots."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import BytesIO, StringIO
import os
from pathlib import Path
import secrets
from struct import pack
import tempfile
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import btrfs_session as session, cow_linux, cow_media, guest_build
    from .efi_kernel import require
else:
    import btrfs_session as session, cow_linux, cow_media, guest_build
    from efi_kernel import require


class Controls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).absolute()

    def test_directory(self):
        where = self.base / 'private'
        with patch('os.getuid', return_value=0), self.assertRaises(ValueError):
            session._session(where, new=True)
        self.assertFalse(where.exists())
        if not os.getuid():
            return
        with session._project(where, True):
            with self.assertRaises(BlockingIOError):
                session._session(where, check=True)
        alias = self.base / 'alias'
        alias.symlink_to(where)
        for path in (alias, alias / 'nested', where / '..' / 'another'):
            with self.assertRaises(ValueError):
                session._session(path, new=True)
        other = where / 'unrelated'
        other.write_bytes(b'keep')
        with self.assertRaisesRegex(ValueError, 'not empty'):
            session._session(where, new=True)
        with self.assertRaisesRegex(ValueError, 'unrelated'):
            session._session(where, check=True)
        with patch.object(Path, 'home', return_value=where), self.assertRaisesRegex(ValueError, 'dedicated'):
            session._session(where, check=True)
        self.assertEqual(other.read_bytes(), b'keep')
        where.chmod(0o750)
        with self.assertRaisesRegex(ValueError, '0700'):
            session._session(where, check=True)

    def test_disk(self):
        disk = self.base / session._DISK
        other = self.base / 'other'
        with other.open('xb') as f:
            f.truncate(cow_media.SIZE)
            os.fchmod(f.fileno(), 0o600)
        disk.symlink_to(other)
        with self.assertRaises(ValueError):
            session._private(disk)
        disk.unlink()
        os.mkfifo(disk)
        with self.assertRaises(ValueError):
            session._private(disk)
        disk.unlink()
        os.link(other, disk)
        with self.assertRaises(ValueError):
            session._private(disk)
        other.unlink()
        disk.chmod(0o644)
        with self.assertRaises(ValueError):
            session._private(disk)
        disk.chmod(0o600)
        session._private(disk)
        disk.write_bytes(b'short')
        with self.assertRaises(ValueError):
            session._private(disk)

    def test_tty_boundary(self):
        self.assertEqual(set(session._KEYS), set(map(chr, range(32, 127))) | {'\n'})
        def frame(tag, data):
            return pack('<BH', tag, len(data)) + data
        start = frame(3, session.vm._BANNER)
        prompt = frame(1, b'\036')
        for bad in (b'', frame(1, b'\033[2J') + prompt, frame(2, b'bad'),
                    frame(4, b'\0'), frame(1, b'truncated')[:-1], prompt[:-1]):
            with self.assertRaises(ValueError):
                session._reply(BytesIO(start + bad), Mock())
        child = Mock()
        child.wait.return_value = 3
        ending = frame(3, b'\nForm Kernel: exit 0x0 \n') + frame(4, b'\0')
        close = frame(1, b'exit\nclosed 1\n')
        with (patch.object(session.scanout, '_Monitor'), patch.object(session, '_send'),
              patch('builtins.input', return_value='exit'), redirect_stdout(StringIO())):
            for bad in (close, ending, close + ending[:-1], close + ending + prompt):
                with self.assertRaises(ValueError):
                    session._talk(child, BytesIO(start + prompt + bad))
            child.wait.return_value = 1
            with self.assertRaises(ValueError):
                session._talk(child, BytesIO(start + prompt + close + ending))


# Linux alone receives the saved bytes, never the expected note or its digest.
_LINUX = cow_linux._START + br'''btrfs check --readonly --check-data-csum /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard /dev/vda /mnt
printf 'BTRFS FILES\n'
test ! -L /mnt/project
test ! -L /mnt/project/docs
test ! -L /mnt/project/docs/note.txt
test -f /mnt/project/docs/note.txt
sha256sum /mnt/project/docs/note.txt
''' + cow_linux._UNMOUNT


def _commands(path, *lines, new=False):
    out = StringIO()
    with patch('builtins.input', side_effect=lines) as read, redirect_stdout(out):
        session._session(path, new=new)
        require(read.call_count == len(lines), 'guest stopped before last command')
    return out.getvalue()


def _crash(path, generation):
    # Kill only this test's private child, after its sync reply but before
    # delivering exit. Verify that the write really did reach the stage.
    send = session._send
    killed = []

    def interrupt(monitor, line):
        if line != 'exit':
            return send(monitor, line)
        stage, = path.glob('.session-*/persist.raw')
        staged = cow_media.inspect(stage.read_bytes())
        require(staged.generation > generation, 'missing pre-crash publication')
        monitor.process.kill()
        killed.append(monitor.process.wait(timeout=5))

    with patch.object(session, '_send', side_effect=interrupt):
        try:
            _commands(path, 'write docs/note.txt discarded', 'sync', 'exit')
        except ValueError as exc:
            if str(exc) != 'no terminal frame' or killed != [-9]:
                raise
        else:
            raise AssertionError('unclean exit accepted')


def exercise(work, pkg):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        path = d / 'private project,one'
        disk = path / session._DISK
        images = session._images(d, pkg)
        token = secrets.token_hex(16)
        literal = 'Form #1: $(echo literal); 100%'
        note = token + '\n' + literal + '\n'
        with patch.object(session, '_build', return_value=images):
            warm = _commands(path, 'mkdir docs', 'write docs/note.txt ' + token,
                             'write unit.form registers x result', 'append unit.form result = x + x',
                             'append unit.form theorem doubled : out1 = in0 + in0 by affine',
                             'check unit.form', 'write ../marker invalid', 'sync', 'exit', new=True)
            first = cow_media.inspect(disk.read_bytes())
            require('Form check failed.' in warm, 'ordinary check accepted an affine-only program')
            require('Use help or a relative project path.' in warm and 'Only exit publishes' in warm
                    and 'Saved Btrfs generation' in warm, 'missing save or path rejection')
            edit = _commands(path, 'cat docs/note.txt', 'append docs/note.txt ' + literal,
                             'cat docs/note.txt', 'exit')
            saved = disk.read_bytes()
            state = cow_media.inspect(saved)
            require(state.fsid == first.fsid and state.generation > first.generation and
                    token + '\n' + note in edit, 'missing cold read and append')
            _crash(path, state.generation)
            require(disk.read_bytes() == saved, 'aborted session changed the project')
            cold = _commands(path, 'ls docs', 'cat docs/note.txt', 'check-rows unit.form', 'exit')
            require('note.txt\n' + note in cold and 'checked doubled by affine' in cold and
                    'Form check failed.' not in cold and 'Unchanged' in cold, 'wrong reopened text or proof')
        session._session(path, check=True)
        require(disk.read_bytes() == saved and list(path.iterdir()) == [disk], 'readback changed storage')
        digest = sha256(note.encode('ascii')).hexdigest().encode('ascii')
        archive = cow_linux._control(_LINUX, ())
        require(token.encode('ascii') not in archive and digest not in archive, 'prefilled Linux archive')
        cow_linux._check_image(d, saved, archive, [digest + b'  /mnt/project/docs/note.txt'])
        print('Form guest edit, append, killed VM after sync, cold reopen and Linux readback passed')


if __name__ == '__main__':
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as temp:
        work = Path(temp).resolve()
        exercise(work, guest_build.kernel_build(work))
