"""Append-only Levenshtein measurements. Run without arguments for a report."""
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import uuid

HERE = Path(__file__).resolve().parent
LOG = Path(os.environ.get('LEV_HISTORY', HERE / 'history.jsonl')).resolve()


def git(*args):
    return subprocess.check_output(['git', '-C', HERE, *args], text=True).strip()


class History:
    def __init__(self, protocol, words=None, cpu=None):
        self.run_id = os.getenv('LEV_PARENT_RUN') or uuid.uuid4().hex
        model = next(line.split(':', 1)[1].strip() for line in
                     Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name'))
        # Same stable length ordering as bench.cpp. Never store the input text.
        digest = None
        if words is not None:
            ordered = sorted(Path(words).read_bytes().split(), key=len)
            digest = hashlib.sha256(b'\n'.join(ordered)).hexdigest()
        try:
            commit = git('rev-parse', 'HEAD')
            subject = git('log', '-1', '--format=%s', commit)
            dirty = bool(git('status', '--porcelain', '--', '.', '../../FormLang', ':!history.jsonl'))
        except subprocess.CalledProcessError:
            commit, subject, dirty = None, 'unversioned', None
        self.meta = dict(run=self.run_id, commit=commit, dirty=dirty,
                         description=os.getenv('LEV_NOTE') or subject, protocol=protocol,
                         cpu=model, affinity=cpu or ','.join(map(str, sorted(os.sched_getaffinity(0)))),
                         input_sha256=digest)

    def record(self, name, **fields):
        row = dict(self.meta, utc=dt.datetime.now(dt.timezone.utc).isoformat(),
                   name=name, **fields)
        line = json.dumps(row, allow_nan=False, separators=(',', ':'))
        with LOG.open('a') as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            f.write(line + '\n')
            f.flush()

    def native(self, line, **fields):
        match = re.fullmatch(r'(.+) median (\S+) ms, min (\S+) ms \(n=(\d+)\)', line.strip())
        if not match:
            return False
        name, median, minimum, count = match.groups()
        if ((name.endswith('AVX2 Myers') and not name.startswith('C++')) or
                name in ('fixed', 'planned', 'unary', 'subsequence+unary')):
            fields['shortcut'] = 'unary'
            if name == 'subsequence+unary':
                fields['shortcut'] += '+subsequence'
        if self.meta['protocol'] == 'native' and name in ('Sys AVX2 Myers', 'asm! AVX2 Myers', 'x86! AVX2 Myers'):
            fields['packing'] = 'overlapping-nine'
            fields['profile'] = 'adaptive-movemask'
            fields['corridor'] = 'adaptive-skew'
            fields['frontier'] = 'score-excess'
            fields['stagger'] = 'four-to-one'
            fields['left'] = 'four-step'
            fields['alphabet'] = 'interval-wildcards'
        self.record(name, median_ms=float(median), min_ms=float(minimum), n=int(count),
                    validation='pairwise DP', proof='not end-to-end verified', **fields)
        return True


def report(rows):
    # Derive changes from the immutable measurements, never replace a slower run.
    first, previous = {}, {}
    for row in rows:
        key = tuple(row.get(k) for k in ('protocol', 'name', 'cpu', 'affinity',
                                         'input_sha256', 'n', 'variant', 'phase'))
        ms = row.get('median_ms')
        def change(old):
            return f'{100*(old-ms)/old:+.2f}%' if old else '-'
        if ms is not None:
            result = f"{ms:g} ms\t{change(previous.get(key))}\t{change(first.get(key))}"
            first.setdefault(key, ms)
            previous[key] = ms
        elif 'kernel_ms' in row:
            result = f"{row['kernel_ms']:g} ms GPU ({row['candidates']} candidates)\t-\t-"
        else:
            result = row['status'] + '\t-\t-'
        rev = (row['commit'] or 'unknown')[:9] + ('*' if row['dirty'] else '')
        label = row['name'] + (f" {row['variant']}" if 'variant' in row else '')
        fixture = (row['input_sha256'] or '-')[:8]
        yield (f"{row['utc']}\t{rev}\t{row['protocol']}\t{row['affinity']}\t{fixture}\t"
               f"{label}\t{result}\t{row['description']}")


if __name__ == '__main__':
    if len(sys.argv) == 1:
        print('UTC\tCommit\tProtocol\tCPU set\tInput\tImplementation\tTime\tSaved vs previous\tSaved vs first\tDescription')
        if not LOG.exists():
            sys.exit(0)
        with LOG.open() as f:
            fcntl.flock(f, fcntl.LOCK_SH)
            for text in report(map(json.loads, f)):
                print(text)
    else:
        history = History(sys.argv[2], sys.argv[1])
        count = 0
        for line in sys.stdin:
            print(line, end='', flush=True)
            count += history.native(line)
        if not count:
            sys.exit('no native measurements recorded')
