#!/usr/bin/env python3
"""Check Lean files with advisory per-theorem timing, using built imports."""
import argparse
import json
import re
import subprocess
import sys

# Lean 4.36 JSON diagnostics contain nested traces rendered as text. Use the
# outer command once, never sum nested tactic and kernel times.
COMMAND = re.compile(r'^\[Elab.command\] \[([0-9.]+)\] ')
THEOREM = re.compile(r'\b(?:theorem|lemma)\s+([^\s:({\[]+)')


def feedback(data, profile):
    match = COMMAND.match(data)
    if not match:
        return None
    header = re.split(r'\n +\[\w[\w.]*\] \[\d', data, maxsplit=1)[0]
    decl = THEOREM.search(re.sub(r'/-.*?-/', '', header, flags=re.S))
    seconds = float(match[1])
    if not decl or seconds < 0.1 or (seconds < 0.5 and not profile):
        return None
    level = 'info' if seconds < 0.5 else 'warning'
    prefix = 'very slow ' if seconds > 2 else ''
    text = f'{level}: {prefix}proof {decl[1]} took {seconds * 1000:.1f} ms (elaboration + checking)'
    if seconds >= 0.5:
        text += '. Prefer induction, invariants, reusable lemmas or explicit witnesses over exhaustive computation where practical.'
    return text


def check(path, profile):
    # Even -j1 can charge a proof for waiting on other async declarations.
    cmd = ['lake', 'env', 'lean', '--json', '-DElab.async=false',
           '-Dtrace.profiler=true', '-Dtrace.profiler.threshold=99', path]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            try:
                msg = json.loads(line)
            except json.JSONDecodeError:
                print(line, end='')
                continue
            if not isinstance(msg, dict) or not {'pos', 'data', 'severity'} <= msg.keys():
                print(line, end='')
                continue
            data = msg['data']
            if msg.get('kind') == 'trace' and COMMAND.match(data):
                text = feedback(data, profile)
                if not text:
                    continue
            else:
                text = f"{msg['severity']}: {data}"
            pos = msg['pos']
            print(f"{msg['fileName']}:{pos['line']}:{pos['column']}: {text}", flush=True)
        return proc.wait()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile', action='store_true', help='also show 100 to <500 ms proofs')
    parser.add_argument('files', nargs='+')
    args = parser.parse_args()
    status = 0
    for path in args.files:
        status = check(path, args.profile) or status
    sys.exit(status)
