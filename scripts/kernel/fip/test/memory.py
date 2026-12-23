"""Optional Linux host snapshot, not Form guest memory or peak usage.
Each split instance repeats the stdio source/sink and runtime. Neither
metric counts kernel pipe buffers. PSS depends on concurrent page sharing.
Requires readable procfs rollups. Samples are sequential, not atomic.
"""
import argparse
import os
import select
import statistics
import subprocess
import time

STREAM = bytes(range(256)) * 4


def kib(pid, file, key):
    with open(f'/proc/{pid}/{file}', 'rb') as rows:
        for row in rows:
            if row.startswith(key):
                _, value, unit = row.split()
                if unit == b'kB':
                    return int(value)
    raise RuntimeError(f'missing {key} in {file}')


class Mismatch(Exception):
    pass


def probe(binary, stages, split, negative=False):
    children = []
    deadline = time.monotonic() + 10

    def remaining():
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError('relay chain')
        return left

    def read(size):
        if not select.select([output], [], [], remaining())[0]:
            raise TimeoutError('relay output')
        return output.read(size)

    try:
        source = subprocess.PIPE
        for count in ([1] * stages if split else [stages]):
            child = subprocess.Popen([binary] + ['relay'] * count, stdin=source,
                                     stdout=subprocess.PIPE, bufsize=0)
            children.append(child)
            if source != subprocess.PIPE:
                source.close()
            source = child.stdout
        output = source
        writer = children[0].stdin
        # One sub-PIPE_BUF write into a fresh empty Linux pipe.
        if writer.write(STREAM) != len(STREAM):
            raise IOError('short write')
        data = bytearray()
        while len(data) < len(STREAM):
            chunk = read(len(STREAM) - len(data))
            if not chunk:
                raise EOFError('short stream')
            data.extend(chunk)
        if negative:
            data[0] ^= 1
        if data != STREAM:
            raise Mismatch('stream mismatch')
        pss = sum(kib(p.pid, 'smaps_rollup', b'Pss:') for p in children)
        pte = sum(kib(p.pid, 'status', b'VmPTE:') for p in children)
        if any(p.poll() is not None for p in children):
            raise RuntimeError('exit before EOF')
        writer.close()
        if read(1):
            raise ValueError('extra output')
        codes = [p.wait(timeout=remaining()) for p in children]
        if any(codes):
            raise RuntimeError(codes)
        return pss, pte
    finally:
        for p in children:
            if p.poll() is None:
                p.kill()
            for stream in (p.stdin, p.stdout):
                if stream:
                    stream.close()
        for p in children:
            p.wait(timeout=2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    binary = parser.parse_args().binary
    if not os.path.isabs(binary):
        parser.error('absolute executable path required')
    try:
        probe(binary, 3, True, negative=True)
    except Mismatch:
        print('negative control: flipped byte rejected')
    else:
        raise RuntimeError('missed corruption')
    print('stages layout median_Pss_KiB median_VmPTE_KiB (5 runs)')
    for stages in (1, 3, 6):
        samples = {False: [], True: []}
        for i in range(5):
            for split in (bool(i % 2), not i % 2):
                samples[split].append(probe(binary, stages, split))
        for split, rows in samples.items():
            print(stages, 'split' if split else 'group',
                  *map(statistics.median, zip(*rows)))


if __name__ == '__main__':
    main()
