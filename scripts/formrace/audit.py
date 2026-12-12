"""Fail on an absent declaration or an unexpected axiom."""
import re
import subprocess
from pathlib import Path

path = Path('scripts/formrace/Audit.lean')
names = re.findall(r'^#print axioms (\S+)', path.read_text(), re.M)
log = subprocess.check_output(['lake', 'env', 'lean', path], text=True)
if not names:
    raise SystemExit('empty kernel audit')
for name in names:
    row = re.search(r"^'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", log, re.M)
    if not row or (row[1] and set(row[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}):
        raise SystemExit(f'missing or unexpected axiom dependency: {name}')
print(f'{len(names)} Form kernel declarations audited')
