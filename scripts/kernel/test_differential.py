"""Run the same offline Python workload on Linux and a built Form Kernel."""
import argparse
from itertools import zip_longest
from pathlib import Path
import subprocess
import tempfile

PYTHON = '/usr/bin/python3'
ENV = {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C'}
TOOLS = ('sort', 'wc', 'cat', 'cut')
PAYLOAD = r'''
import os, socket, subprocess, sys
if len(sys.argv) == 2:
    os.chdir(sys.argv[1])

def check(name, operation, *args):
    try:
        value = operation(*args)
    except OSError as error:
        value = ('errno', error.errno)
    print(name, repr(value))

os.mkdir('box')
os.chdir('box')
for i in range(1, 49):
    path = 'f%02d' % i
    data = bytes((j * 17 + i) % 256 for j in range(i * 3 + 1))
    def test(label, *args):
        check(path + '/' + label, *args)
    fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_RDWR, 0o600)
    test('write', os.write, fd, data[:i])
    test('writev', os.writev, fd, [data[i:i+1], b'', data[i+1:]])
    test('size', lambda: os.fstat(fd).st_size)
    times = (1000000000000000000 + i, 1700000001000000000 + i * 19)
    test('utimensat', lambda: os.utime(path, ns=times))
    test('stat-times', lambda: (os.stat(path).st_atime_ns, os.stat(path).st_mtime_ns))
    test('futimens', lambda: os.utime(fd, ns=times[::-1]))
    test('fd-times', lambda: (os.fstat(fd).st_atime_ns, os.fstat(fd).st_mtime_ns))
    alias = os.dup(fd)
    test('dup-cloexec', os.get_inheritable, alias)
    test('seek', os.lseek, alias, i, 0)
    test('shared', os.read, fd, 3)
    test('offset', os.lseek, alias, 0, 1)
    for offset in (0, i+1, len(data)-1, len(data), len(data)+7):
        for size in (0, 1, 4, 17, 151):
            test(f'pread-{offset}-{size}', os.pread, fd, size, offset)
    test('unchanged', os.lseek, fd, 0, 1)
    for split in (0, 1, 7, 31, 128):
        os.lseek(fd, 0, 0)
        parts = [bytearray(split), bytearray(5)]
        test(f'readv-{split}', os.readv, fd, parts)
        test(f'buffers-{split}', bytes, parts[0]+parts[1])
    test('overwrite', os.pwrite, alias, b'ABC', i+2)
    test('truncate', os.ftruncate, fd, i+4)
    os.close(alias)
    os.close(fd)
    test('closed', os.read, fd, 1)
    fd = os.open('./../box//' + path, os.O_RDONLY)
    test('reopen', os.read, fd, 256)
    test('readonly', os.write, fd, b'x')
    os.close(fd)
    test('notdir', os.stat, path+'/child')
    test('exclusive', os.open, path, os.O_CREAT | os.O_EXCL)
    test('directory', lambda: path in os.listdir('.'))
    r, w = os.pipe()
    test('pipe-writev', os.writev, w, [data[:i], data[i:]])
    os.close(w)
    test('pipe-prefix', os.read, r, i+1)
    test('pipe-rest', os.read, r, 256)
    test('pipe-eof', os.read, r, 1)
    os.close(r)
    os.rename(path, path+'.new')
    test('renamed', os.stat, path)
    os.unlink(path+'.new')
    test('empty', os.listdir, '.')

for length in (511, 512, 513, 4095, 4096, 4097, 8191, 8192, 8193):
    block = (bytes(range(256)) * 33)[:length]
    fd = os.open('boundary', os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o600)
    check(f'block-{length}', os.writev, fd, [block[:255], block[255:]])
    for start in (0, 510, 4094, 8190, length):
        check(f'window-{length}-{start}', os.pread, fd, 8, start)
    check(f'hole-write-{length}', os.pwrite, fd, b'end', length+31)
    check(f'hole-read-{length}', os.pread, fd, 40, length-2)
    os.close(fd)

with socket.socket() as server, socket.socket() as client:
    server.bind(('127.0.0.1', 0))
    server.listen(1)
    client.connect(server.getsockname())
    with server.accept()[0] as peer:
        for i in range(1, 17):
            client.sendall(data[:i])
            check(f'tcp-{i}', peer.recv, i)
            peer.sendall(data[-i:])
            check(f'reply-{i}', client.recv, i)
            client.sendall(data[:i])
            check(f'wait-{i}', peer.recv, i, socket.MSG_WAITALL)
            peer.sendall(data[-i:])
            check(f'wait-reply-{i}', client.recv, i, socket.MSG_WAITALL)

page = bytearray(b'a' * 8192)
pid = os.fork()
if not pid:
    page[:] = b'b' * len(page)
    os._exit(37 if page[4096] == 98 else 1)
check('child-status', lambda: os.waitpid(pid, 0)[1])
check('private-pages', page.count, 97)
for args in [('sort', '-u'), ('wc', '-l'), ('cat', '-n'), ('cut', '-d:', '-f2')]:
    result = subprocess.run(['/usr/bin/'+args[0], *args[1:]], input=b'z:3\na:1\nz:3\n',
                            capture_output=True, env={'LC_ALL':'C'})
    if result.returncode:
        raise RuntimeError((args, result.returncode, result.stdout, result.stderr))
    print('job/'+args[0], repr((result.returncode, result.stdout, result.stderr)))
'''


def bindings():
    lib = Path(subprocess.check_output([PYTHON, '-IBS', '-c',
               'import sysconfig; print(sysconfig.get_path("stdlib"))'], env=ENV, text=True).strip())
    for exe in [PYTHON, *('/usr/bin/'+tool for tool in TOOLS)]:
        yield from ('--elf', exe, exe)
    for package in ('.', 'encodings', 'collections', 're', 'importlib', 'string'):
        for path in sorted((lib / package).glob('*.py')):
            yield from ('--file', path, path)
    for path in sorted((lib / 'lib-dynload').glob('*.so')):
        if path.name.split('.')[0] in {'_socket', '_posixsubprocess', 'math', 'select', 'fcntl', '_struct'}:
            yield from ('--elf', path, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel')
    kernel = parser.parse_args().kernel.resolve()
    cmd = [PYTHON, '-IBSu', '-c', PAYLOAD]
    with tempfile.TemporaryDirectory() as cwd:
        def run(argv):
            result = subprocess.run(argv, cwd=cwd, env=ENV, capture_output=True,
                                    stdin=subprocess.DEVNULL, timeout=90, text=True)
            if result.returncode or result.stderr:
                raise RuntimeError((result.returncode, result.stdout[-300:], result.stderr))
            return result.stdout.splitlines()
        expected = run(cmd)
        actual = run([kernel, '--kvm', '--memory', '512', '--output-bytes', '2097152',
                      *bindings(), '--', *cmd, '/tmp'])
    names = [line.split()[0] for line in expected]
    if len(set(names)) != len(names) or len(names) < 3000:
        raise RuntimeError('duplicate or insufficient Linux checks')
    errors = 0
    for linux, guest in zip_longest(expected, actual):
        if linux != guest or (linux and linux.endswith("('errno', 38)")):
            print(f'Linux: {linux} KVM: {guest}')
            errors += 1
    print(f'{len(names)} checks, {errors} mismatches')
    return bool(errors)


if __name__ == '__main__':
    raise SystemExit(main())
