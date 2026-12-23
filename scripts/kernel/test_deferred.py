"""Reject paired scheduler/plan changes even with freshly pinned closures."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import unittest
import tempfile


ROOT = Path(__file__).resolve().parent
CASES = (
    ('rseq-check', 'value = call rseqInterrupt frame', 'value = call rseqInterrupt t',
     'interrupt frame (fun (valid', 'interrupt thread (fun (valid'),
    ('rseq-error', 'call taskRetire 11 1', 'call taskRetire 11 0',
     'retire (lit 0xb) (lit 0x1)', 'retire (lit 0xb) (lit 0x0)'),
    ('rseq-save', 'saveFrame:\ncall taskSave t frame', 'saveFrame:\ncall taskSave t t',
     'save thread frame (fun (a : V) => beginPass)', 'save thread thread (fun (a : V) => beginPass)'),
    ('selection', 'if state == TASK_DEFERRED goto active',
     'if state == TASK_DEFERRED goto skip', 'eq state (lit 0x7) active other',
     'eq state (lit 0x7) other other'),
    ('frame', 'call taskRestore t frame', 'call taskRestore t t',
     'restore thread frame (fun', 'restore thread thread (fun'),
    ('consume', 'dispatch:\nstore64 t 1', 'dispatch:\nstore64 t 2',
     'store thread z (lit 0x1) (ret (lit 0x1))', 'store thread z (lit 0x2) (ret (lit 0x1))'),
    ('normal', 'if state == TASK_RUN goto done', 'if state == TASK_RUN goto dispatch',
     '(eq state (lit 0x1) (ret z) (\n        let finish :=',
     '(eq state (lit 0x1) (store thread z (lit 0x1) (ret (lit 0x1))) (\n        let finish :='),
    ('dispatch', 'dispatch:\nstore64 t 1\nreturn 1', 'dispatch:\nstore64 t 1\nreturn 0',
     'store thread z (lit 0x1) (ret (lit 0x1))', 'store thread z (lit 0x1) (ret z)'),
)


def exercise(form, root):
    arch = root / 'Architecture.form'

    def check(name):
        pin = hashlib.sha256(arch.read_bytes()).hexdigest()
        return subprocess.run([form, '--architecture', pin, '--proof-frame', 'Task.form', name],
                              cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    result = check('good')
    if result.returncode or not (root / 'good').stat().st_size:
        raise AssertionError(result.stdout[-500:])
    for name, old, new, plan, replacement in CASES:
        for file, before, after in [('Task.form', old, new), ('ScheduleFlow.form', plan, replacement)]:
            text = (ROOT / file).read_text()
            if text.count(before) != 1:
                raise AssertionError((file, before))
            (root / file).write_text(text.replace(before, after))
        stale = check(name)
        digest = re.search(r'computed SHA256: ([0-9a-f]{64})', stale.stdout)
        if not stale.returncode or not digest:
            raise AssertionError(stale.stdout[-500:])
        arch.write_text(re.sub(r'(?m)^module Task .*$', 'module Task ' + digest[1], arch.read_text()))
        bad = check(name)
        law = ('preemptChecked' if name.startswith('rseq-') else
               'RunQueueChecked' if name == 'selection' else 'activeDispatchChecked')
        if f'declaration {law} failed type checking' not in bad.stdout:
            raise AssertionError(bad.stdout[-500:])
        if not bad.returncode or (root / name).exists():
            raise AssertionError(name)


class Deferred(unittest.TestCase):
    def test_repinned_dispatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            for source in ROOT.glob('*.form'):
                shutil.copyfile(source, Path(tmp) / source.name)
            exercise(ROOT.parents[1] / 'form', Path(tmp))


if __name__ == '__main__':
    unittest.main()
