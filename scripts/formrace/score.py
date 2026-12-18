"""Measure source footprint and warm rechecking, not author time or proof quality."""
import re
import subprocess
import time
import sys
from pathlib import Path

# Reference statements only. Excludes the maintained Form sources and
# boot orchestration. All definitions that contribute to a statement count.
features = {
    'KCarve': {'checkCode', 'commitCode', 'yesCode', 'noCode', 'carve'},
    'KReady': {'setup', 'probe', 'accept', 'scan', 'schedule'},
    'KPipe': {'checkSend', 'checkRecv', 'transfer', 'finish', 'wrap', 'body', 'send', 'receive'},
    'KMap': {'check', 'writePte', 'code', 'mapCode', 'unmapCode'},
}


def counts(path, runtime):
    source = re.sub(r'/-.*?-/', '', path.read_text(), flags=re.S)
    found = set()
    lines = [0, 0]
    live = False
    for line in source.splitlines():
        line = line.split('--', 1)[0].rstrip()
        if not line:
            continue
        if not line[0].isspace():
            decl = re.match(r'(?:private )?def (\w+)\b', line)
            live = bool(decl and decl[1] in runtime)
            if live:
                found.add(decl[1])
        if not line.startswith(('import ', 'namespace ', 'open ', 'end ', 'set_option ')):
            lines[int(not live)] += 1
    if found != runtime:
        raise ValueError(f'update runtime inventory in {path}: missing {runtime-found}')
    return lines


print('feature,reference_statement_lines,spec_proof_support_lines,warm_check_ms')
for name, defs in features.items():
    path = Path('FormLang/Sys') / (name + '.lean')
    start = time.monotonic()
    subprocess.run(['scripts/check-proof.py', str(path)], check=True, stdout=sys.stderr)
    elapsed = round((time.monotonic() - start) * 1000)
    print(name, *counts(path, defs), elapsed, sep=',')
