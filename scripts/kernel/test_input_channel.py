"""Direct KVM private input ABI. Serial, no host sockets or external services."""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import select
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
LARGE = (17 << 20) + 37
MAX = 1 << 30
PROBE = r'''
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)

static int attempt(int fd, unsigned port) {
    struct sockaddr_in addr = {.sin_family = AF_INET, .sin_port = htons(port),
                               .sin_addr.s_addr = htonl(0x7f000002)};
    return connect(fd, (struct sockaddr *)&addr, sizeof addr);
}

static int denied(unsigned port) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    OK(fd >= 0);
    OK(attempt(fd, port) == -1);
    OK(close(fd) == 0);
    return 0;
}

static int consume(int fd, unsigned total, int live) {
    unsigned char buf[32768];
    struct pollfd p = {.fd = fd, .events = POLLIN};
    if (live) {
        OK(poll(&p, 1, 0) == 0);
        OK(write(1, "ready\n", 6) == 6);
        OK(poll(&p, 1, 15000) == 1 && (p.revents & POLLIN));
    }
    for (unsigned pos = 0; pos < total;) {
        ssize_t n = read(fd, buf, sizeof buf);
        OK(n > 0 && (unsigned)n <= total - pos);
        for (ssize_t i = 0; i < n; i++, pos++)
            OK(buf[i] == (unsigned char)(pos ^ (pos >> 8) ^ (pos >> 16) ^ (pos >> 24)));
    }
    if (live) {
        OK(write(1, "drained\n", 8) == 8);
        OK(poll(&p, 1, 15000) == 1 && (p.revents & (POLLIN | POLLHUP)));
    }
    OK(read(fd, buf, sizeof buf) == 0 && read(fd, buf, 1) == 0);
    return 0;
}

int main(int argc, char **argv) {
    OK(argc == 2);
    const char *mode = argv[1];
    if (!strcmp(mode, "invalid")) return 2; // Never connect on CLI rejection tests.
    if (!strcmp(mode, "large-native")) return consume(0, (17u << 20) + 37, 0);
    if (!strcmp(mode, "selftest")) return consume(0, 65539, 1);
    if (!strcmp(mode, "deny")) {
        OK(!denied(1));
    } else {
        OK(!denied(2)); // wrong virtual port must not consume the capability
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        OK(fd >= 0 && !attempt(fd, 1));
        OK(!denied(1));
        unsigned char b;
        OK(write(fd, "x", 1) == -1);
        OK(recv(fd, &b, 1, MSG_PEEK) == -1);
        int live = !strcmp(mode, "live");
        unsigned total = live ? 65539 : !strcmp(mode, "large") ? (17u << 20) + 37 : 19;
        OK(!consume(fd, total, live));
        OK(close(fd) == 0);
        OK(!denied(1));
    }
    puts("ok");
    return 0;
}
'''


def compile_probe(work):
    binary = work / 'probe'
    subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                   input=PROBE.encode(), cwd=work, env=dict(os.environ, TMPDIR=str(work)),
                   check=True, timeout=30)
    return binary


def remaining(deadline):
    timeout = deadline - time.monotonic()
    if timeout <= 0:
        raise TimeoutError('input channel deadline')
    return timeout


def expect(fd, data, deadline):
    while data:
        if not select.select([fd], [], [], remaining(deadline))[0]:
            raise TimeoutError('waiting for guest')
        part = os.read(fd, len(data))
        if not part or not data.startswith(part):
            raise AssertionError(('unexpected guest output', part))
        data = data[len(part):]


def feed(fd, size, deadline):
    # Vary every 64 KiB block as well as every byte. Keep only one block live.
    base = bytes((i ^ (i >> 8)) & 255 for i in range(65536))
    for offset in range(0, size, len(base)):
        key = ((offset >> 16) ^ (offset >> 24)) & 255
        block = memoryview(base.translate(bytes(i ^ key for i in range(256))))[:size-offset]
        while block:
            if not select.select([], [fd], [], remaining(deadline))[1]:
                raise TimeoutError('feeding guest')
            block = block[os.write(fd, block):]


def run(cmd, work, mode, source='pipe'):
    deadline = time.monotonic() + (120 if mode == 'large' else 30)
    with ExitStack() as stack:
        reader, writer = os.pipe()
        stack.callback(os.close, reader)
        sink = stack.enter_context(os.fdopen(writer, 'wb', buffering=0))
        os.set_blocking(writer, False)
        os.set_blocking(reader, source in ('blocking', 'selftest'))
        fd = writer if source == 'write' else reader
        if source == 'regular':
            fd = stack.enter_context((work / 'probe').open('rb')).fileno()
            os.set_blocking(fd, False)
        if mode == 'tail':
            feed(writer, 29, deadline)  # Leave the writer open through both EOF reads.
        elif mode in ('invalid', 'deny') and fd != writer:
            sink.close()
        flags = fcntl.fcntl(fd, fcntl.F_GETFL)
        with subprocess.Popen(cmd, cwd=work, stdin=fd, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            try:
                if mode in ('live', 'selftest'):
                    expect(child.stdout.fileno(), b'ready\n', deadline)
                    feed(writer, 65539, deadline)
                    expect(child.stdout.fileno(), b'drained\n', deadline)
                    sink.close()
                elif mode == 'large':
                    feed(writer, LARGE, deadline)
                    sink.close()
                out, err = child.communicate(timeout=remaining(deadline))
            finally:
                if child.poll() is None:
                    child.kill()
        if fcntl.fcntl(fd, fcntl.F_GETFL) != flags:
            raise AssertionError(('changed host fd0 flags', source))
        expected = (0, b'' if source == 'selftest' else b'ok\n', b'')
        if mode == 'invalid' or (mode == 'deny' and child.returncode == 1):
            expected = (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
        if (child.returncode, out, err) != expected:
            raise AssertionError((cmd, source, child.returncode, out, err))
        if mode == 'tail' and os.read(reader, 11) != bytes(range(19, 29)):
            raise AssertionError('host pipe consumed past grant')


def exercise(kernel, work):
    binary = compile_probe(work)

    def check(args, mode='invalid', source='pipe'):
        cmd = [kernel, *args, '--memory', '256', '--elf', '/probe', binary, '--', '/probe', mode]
        run(cmd, work, mode, source)

    grant = ('--input-bytes', '19')
    for engine in ('--pair', '--tcg'):
        check((engine, *grant))
        check((*grant, engine))
    for other in [('--stdin',), ('--allow-tcp', '127.0.0.2:1')]:
        check(('--kvm', *other, *grant))
        check(('--kvm', *grant, *other))
    check(('--kvm', *grant, *grant))
    for value in ('0', str(MAX + 1), '-1'):
        check(('--kvm', '--input-bytes', value))
    for source in ('regular', 'blocking', 'write'):
        check(('--kvm', *grant), 'deny', source)
    for mode, limit in [('tail', 19), ('live', MAX), ('large', LARGE)]:
        check(('--kvm', '--input-bytes', str(limit)), mode)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=ROOT / '.lake/serverless/form-kernel')
    parser.add_argument('--selftest', action='store_true', help='native pipe only, no sockets or kernel')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        if args.selftest:
            binary = compile_probe(work)
            run([binary, 'selftest'], work, 'selftest', 'selftest')
            run([binary, 'large-native'], work, 'large', 'selftest')
        else:
            exercise(args.kernel.resolve(), work)
