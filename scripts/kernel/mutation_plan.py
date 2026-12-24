"""Test-only selectors for paired instruction and proof mutations."""
import re
import shutil
import subprocess


def plan_name(profile, segment):
    """Find the unique entry or loop cut; cut names need not be P_<proc>_<label>."""
    matches = []
    for line in profile.splitlines():
        match line.split():
            case ['flow', proc, name, *_] if segment == proc:
                matches.append(name)
            case ['cut', proc, label, name, *_] if segment == proc + '_' + label:
                matches.append(name)
    if len(matches) != 1:
        raise ValueError(f'expected one plan for {segment}, found {matches}')
    return matches[0]


def check_dispatch(test, directory, compiler, cases):
    """Reject each changed instruction alone and paired with the matching plan."""
    for path in directory.glob('*.form'):
        shutil.copyfile(path, test.cwd / path.name)
    profile = test.cwd / 'Architecture.form'
    pinned = profile.read_bytes()
    frame = test.cwd / 'frame'

    def check(source):
        # Strict Fd and Device peer replays can exceed 180 s under build load.
        return subprocess.run([compiler, '--proof-frame', source.name, frame],
                              cwd=test.cwd, capture_output=True, timeout=600)

    current = None
    for module, flow, segment, law, before, after, old, new in cases:
        # Device owns the transfer body and imports both independent Fd laws.
        # Exercise the same root for instruction-only and paired changes.
        if module == 'Fd' and segment.split('_', 1)[0] == 'fdTransfer':
            module = 'Device'
        source = test.cwd / (module + '.form')
        plan = test.cwd / (flow + 'Flow.form')
        code, model = source.read_text(), plan.read_text()
        # All three inputs are restored between cases. Run the unchanged
        # positive once for each root, never cache a mutated check.
        if current != module:
            valid = check(source)
            test.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            test.assertTrue(good)
            current = module
        test.assertEqual(frame.read_bytes(), good)
        test.assertEqual(code.count(before), 1)
        test.assertEqual(model.count(old), 1)
        source.write_text(code.replace(before, after))
        try:
            for paired in (False, True):
                with test.subTest(segment=segment, change=after, paired=paired):
                    profile.write_bytes(pinned)
                    if paired:
                        plan.write_text(model.replace(old, new))
                    stale = check(source)
                    test.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    test.assertIsNotNone(digest, stale.stderr)
                    test.assertEqual(frame.read_bytes(), good)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    test.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check(source)
                    target = law if paired else 'ArchFlow_' + segment
                    test.assertEqual(rejected.returncode, 1)
                    test.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    test.assertEqual(frame.read_bytes(), good)
        finally:
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)
