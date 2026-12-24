"""Check five offline LTP 20240524 syscall binaries (trusted builds only).

Source: https://github.com/linux-test-project/ltp/releases/download/20240524/ltp-full-20240524.tar.xz
SHA256: 2b7c07bb281b7ec49981eeb06c4b66f147b103977254632678d384034f6e9663
Also recorded by Buildroot 2024.11 package/ltp-testsuite/ltp-testsuite.hash.
In a private x86-64 Arch build directory unpack that verified archive, then
from the extracted root (no installation or changes to upstream sources):

    set -eu
    ./configure
    make -j2 -C lib
    mkdir ../bin
    for t in getuid01 pipe01 read01 dup01 getpid02; do
        d=testcases/kernel/syscalls/${t%??}
        make -j2 -C "$d" "$t"
        cp "$d/$t" ../bin/
    done

Run python3 ltp_checks.py --bin-dir /absolute/path/to/bin --backend linux
then repeat with --backend kvm or tcg and --kernel /path/to/form-kernel.
Linux requires unprivileged bubblewrap and Arch glibc. Only its harness sees
synthetic memory inventory instead of host procfs. No memory tests are run.
The guest gets only --elf and must supply its own procfs and temporary space.
These observations are not a proof or an assessment of the whole LTP suite.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


CASES = {
    'getuid01': (r'getuid\(\) returned [0-9]+',),
    'pipe01': (r'pipe\(\) functionality is correct',),
    'read01': (r'read\(2\) returned 512',),
    'dup01': (r'dup\(fd\) returned fd [0-9]+',
              r'buf1\.st_ino == buf2\.st_ino \([0-9]+\)'),
    'getpid02': (r'child getppid\(\) == parent getpid\(\) \([0-9]+\)',
                 r'child getpid\(\) == parent fork\(\) \([0-9]+\)'),
}


def passed(name, status, output):
    expected = CASES[name]
    lines = output.splitlines()
    if status != 0 or len(lines) < 6 or lines[-6:] != [
            'Summary:', f'passed   {len(expected)}', 'failed   0', 'broken   0',
            'skipped  0', 'warnings 0']:
        return False
    messages = []
    version = False
    for line in lines[:-6]:
        if not line:
            continue
        if re.search(r'\bT?(?:FAIL|CONF|BROK|WARN|SKIP)(?:PED)?\b', line, re.I):
            return False
        info = re.fullmatch(r'tst_\w+\.c:[0-9]+: TINFO: (.+)', line)
        if info:
            if info[1].startswith('LTP version:'):
                if version or info[1] != 'LTP version: 20240524':
                    return False
                version = True
            continue
        match = re.fullmatch(name + r'\.c:[0-9]+: TPASS: (.+)', line)
        if not match:
            return False
        messages.append(match[1])
    return version and len(messages) == len(expected) and all(
        re.fullmatch(pattern, msg) for pattern, msg in zip(expected, messages))


def command(backend, kernel, binary, directory):
    path = '/' + binary.name
    if backend != 'linux':
        # LTP treats a parent of PID 1 as an orphaned worker. Keep a real
        # guest init above its harness and propagate the unmodified verdict.
        return [kernel, '--' + backend, '--memory', '256', '--elf', path, binary,
                '--elf', '/bin/sh', '/bin/sh', '--', '/bin/sh', '-c',
                '"$1"; status=$?; exit "$status"', 'init', path]
    meminfo = directory / 'meminfo'
    meminfo.write_text('MemAvailable: 262144 kB\nSwapFree: 0 kB\n')
    loader = 'ld-linux-x86-64.so.2'
    return ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
            '--ro-bind', '/usr/lib/' + loader, '/lib64/' + loader,
            '--ro-bind', '/usr/lib/libc.so.6', '/usr/lib/libc.so.6',
            '--symlink', 'usr/lib', '/lib', '--ro-bind', meminfo, '/proc/meminfo',
            '--tmpfs', '/tmp', '--chdir', '/tmp', '--ro-bind', binary, path, path]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--bin-dir', required=True, type=Path)
    parser.add_argument('--backend', required=True, choices=('linux', 'kvm', 'tcg'))
    parser.add_argument('--kernel', type=Path, default=Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel')
    args = parser.parse_args()
    failures = 0
    for name in CASES:
        binary = args.bin_dir.resolve() / name
        if binary.is_symlink() or not binary.is_file():
            parser.error(f'expected regular binary: {binary}')
        with tempfile.TemporaryDirectory() as cwd:
            cmd = command(args.backend, args.kernel.resolve(), binary, Path(cwd))
            try:
                result = subprocess.run(cmd, cwd=cwd, env={'PATH': '/usr/bin:/bin', 'LC_ALL': 'C'},
                                        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                print(args.backend, name, 'TIMEOUT')
                failures += 1
                continue
            ok = passed(name, result.returncode, result.stdout)
            print(args.backend, name, 'PASS' if ok else 'FAIL', 'status', result.returncode)
            if not ok:
                failures += 1
                print(result.stdout[-2000:])
    return bool(failures)


if __name__ == '__main__':
    raise SystemExit(main())
