#!/usr/bin/env python3
"""Architecture induction across entry, loop resume and forward calls."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

FORM = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'form'
ROOT = Path(__file__).resolve().parents[1]
WORDS = (ROOT / 'scripts/kernel/Words.form').read_text()
WORD = next(line for line in WORDS.splitlines(True) if line.startswith('def W64 '))
OPS = '''(V R : Type1) (n : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)'''
LOOP = OPS + ' (a b : V -> (V -> R) -> R) (again : V -> R)'
ROWS = '''invariant Safe W64 Good Good startGood
step keep Simple sameGood
step spin Cycle sameGood
resume spin top Cycle sameGood
external peer Same sameGood
'''
ARGS = 'W64 W64 ident ident branch branch ' + 'first ' * 9 + 'readOp ' * 6 + 'writeOp ' * 4
LIB = WORD + '''def ident (x : W64) : W64 := x
def branch (x y l r : W64) : W64 := r
def first (x y : W64) : W64 := x
def readOp (x y : W64) (k : W64 -> W64) : W64 := k x
def writeOp (x y z r : W64) : W64 := r
def invoke (x : W64) (k : W64 -> W64) : W64 := k x
def Good (x : W64) : Prop := forall (P : W64 -> Prop), P 0x0 -> P x
def BootOne (x : W64) : Prop := forall (P : W64 -> Prop), P 0x1 -> P x
def Same (x y : W64) : Prop := forall (P : W64 -> Prop), P x -> P y
theorem startGood (x : W64) (h : Good x) : Good x := h
theorem sameGood (x y : W64) (e : Same x y) (h : Good x) : Good y := e Good h
''' + f'''def Simple (p : forall {OPS} (v : V), R) (x y : W64) : Prop := Same (p {ARGS}x) y
def Cycle (p : forall {LOOP} (v : V), R) (x y : W64) : Prop := Same (p {ARGS}invoke invoke ident x) y
'''


def digest(text):
    return sha256(text.encode()).hexdigest()


def fixture(work, changed=False, rows=ROWS, *, shared=False):
    (work / 'Logic.form').write_text(LIB)
    source = f'''import Logic
system implements Model
proc keep x
return {'1' if changed else 'x'}
end
proc spin x
top:
call keep x
call peer x
if x == 0 goto top
return x
end
def plain {OPS} (x : V) : R := ret {'(n 0x1)' if changed else 'x'}
def enter {LOOP} (x : V) : R := again x
def loopPlan {LOOP} (x : V) : R := a x (fun (u : V) => b x (fun (v : V) => eq x (n 0x0) (again x) (ret x)))
'''
    peer = f'''import Logic
system implements Model
proc peer x
return x
end
def other {OPS} (x : V) : R := ret x
'''
    extra = other_rows = ''
    if shared:
        source = source.replace('def plain', 'proc relay x\ncall peer x\ncall echo x\nreturn x\nend\ndef plain')
        source += f'''def relayPlan {OPS} (a b : V -> (V -> R) -> R) (x : V) : R :=
  b x (fun (u : V) => a x (fun (v : V) => ret x))
def Relay (p : forall {OPS} (a b : V -> (V -> R) -> R) (x : V), R) (x y : W64) : Prop :=
  Same (p {ARGS}invoke invoke x) y
'''
        extra = 'proc relay 1 -----/----- echo peer\nflow relay relayPlan\n'
        peer += WORDS[WORDS.index('def wLo '):WORDS.index('theorem wSelf ')]
        peer += '''word echo x where
  return x
theorem echoResult (x : W64) : WSame (echo x) (ident x) := fun (P : W64 -> Prop) (h : P (wPack x)) => h
def WordPlan (p : W64 -> W64) (x y : W64) : Prop := Same (p x) y
'''
        other_rows = 'proc echo 1 -----/-----\nresult echo ident echoResult\n'
    for name, body in [('A', source), ('B', peer)]:
        (work / f'{name}.form').write_text(body)
    a = digest(f'A\0{source}\0Logic\0{LIB}\0')
    b = digest(f'B\0{peer}\0Logic\0{LIB}\0')
    return f'''architecture 2
module A {a}
proc keep 1 -----/-----
flow keep plain
proc spin 1 -----/----- keep peer
flow spin enter
cut spin top loopPlan x
{extra}law sameGood : forall (x y : W64), Same x y -> Good x -> Good y
{rows}module B {b}
proc peer 1 -----/-----
flow peer other
{other_rows}law sameGood : forall (x y : W64), Same x y -> Good x -> Good y
'''


def check_prelude():
    # Only the seven induction declarations are embedded, not the path library.
    library = (ROOT / 'FormLang/Invariant.form').read_text().split('def ArchPath :', 1)[0]
    rows = (ROOT / 'bootstrap/host.txt').read_text().splitlines()
    ids = {str(i) for i in range(874, 881)}
    native = [body for key, _, body in (line.partition(' ') for line in rows) if key in ids]
    if len(native) != 7 or ' '.join(native).split() != library.split():
        raise AssertionError('native induction prelude differs from FormLang/Invariant.form')


def exercise(work):
    check_prelude()

    def run(profile, mode='--check', root='A', reject=None, *, modules='A B', approval=None):
        (work / 'Model.form').write_text(profile)
        key = f':{approval}' if approval else ''
        args = [FORM, mode, '--architecture', f'2:{digest(profile)}{key} {modules}', work / f'{root}.form']
        with tempfile.TemporaryDirectory(dir=work) as directory:
            out = Path(directory)
            if mode == '--assembly-set':
                args.append(out)
                names = [f'{peer}.s' for peer in modules.split()]
            elif mode in ('--proof-frame', '--assembly'):
                args.append(out / 'out')
                names = ['out']
            else:
                names = []
            before = {name: b'previous output' for name in names} if reject else {}
            for name, contents in before.items():
                (out / name).write_bytes(contents)
            result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=15)
            files = {p.name: p.read_bytes() for p in out.iterdir()}
            if reject:
                if result.returncode != 1 or reject not in result.stderr:
                    raise AssertionError((reject, result))
                if files != before or (mode == '--model' and result.stdout):
                    raise AssertionError(('published on failure', result))
            else:
                if result.returncode or set(files) != set(names) or not all(files.values()):
                    raise AssertionError(result)
                if mode == '--model' and not result.stdout.startswith('assembly 1 '):
                    raise AssertionError(result)
            return result.stdout + result.stderr

    # Both coherent implementations satisfy the old flow and law contract.
    for changed in (False, True):
        run(fixture(work, changed, rows=''))
    profile = fixture(work)
    log = run(profile)
    for name in ('ArchStart_Safe', 'ArchSteps_Safe', 'ArchInvariant_Safe'):
        if f'checked {name} ' not in log:
            raise AssertionError((name, log))
    header, first, second, resume, external = ROWS.splitlines(True)
    echo = 'external echo Same sameGood\n'
    shared = header + first + second + resume + 'step relay Relay sameGood\n' + external + echo
    other = 'invariant Remote W64 Good Good startGood\nstep peer Simple sameGood\nstep echo WordPlan sameGood\n'
    combined = fixture(work, rows=shared, shared=True) + other
    for root, names in [('A', ('ArchStep_relay', 'ArchInvariant_Safe')),
                        ('B', ('ArchResult_echo', 'ArchStep_echo', 'ArchInvariant_Remote'))]:
        log = run(combined, root=root)
        for name in names:
            if f'checked {name} ' not in log:
                raise AssertionError((name, log))
    run(combined.replace('Remote W64 Good', 'Remote W64 BootOne'),
        reject='declaration ArchStart_Remote failed type checking')
    # First use is peer in spin, then echo in relay despite relay's sorted edges.
    for bad in (combined.replace(external + echo, echo + external),
                combined.replace(echo, ''), combined.replace(external, external * 2),
                combined.replace(resume, '').replace(external, resume + external),
                combined.replace(resume, external + resume).replace(external + echo, echo),
                combined.replace(shared, shared + 'law startGood : forall (x : W64), Good x -> Good x\n')):
        run(bad, reject='invariant')
    for line, fields in [(header, (1, 2, 3, 4, 5)), (first, (3,)),
                         (resume, (2, 3, 4)), (external, (2, 3))]:
        for field in fields:
            tokens = line.split()
            tokens[field] = 'ArchKeep_keep'
            run(combined.replace(line, ' '.join(tokens) + '\n'), reject='invariant')
    for bad in (ROWS.replace(first, ''), ROWS.replace(resume, ''), ROWS.replace(external, ''),
                header + second + resume + first + external, ROWS.replace('top', 'other'),
                ROWS.replace('peer', 'keep'), ROWS + external, ROWS + ROWS,
                ROWS.replace('Simple', 'ArchBody_keep')):
        run(fixture(work, rows=bad), reject='invariant')
    run(fixture(work, rows=ROWS.replace('startGood', 'sameGood')),
        reject='declaration ArchStart_Safe failed type checking')
    for mode in ('--check', '--assembly-set', '--model', '--proof-frame', '--assembly', '--cost'):
        # B does not call A. Even that root must check A before publication.
        run(fixture(work), mode, 'B')
        run(fixture(work, changed=True), mode, 'B', 'declaration ArchStep_keep failed type checking')
        profile = fixture(work)
        with (work / 'A.form').open('a') as source:
            source.write('# stale closure\n')
        run(profile, mode, 'B', 'architecture source closure differs')
    run(fixture(work))

    # Combine both features in one native proof input. Neither proof-only
    # contract can disappear by refreshing the profile's *source* hash.
    (work / 'Logic.form').write_text(LIB)
    source = f'''import Logic
system implements Model
proc keep x
return 0
end
def plain {OPS} (x : V) : R := ret (n 0x0)
theorem constantGood (x y : W64) (k : Same 0x0 y) (h : Good x) : Good y := k
'''
    (work / 'A.form').write_text(source)
    stamp = digest(f'A\0{source}\0Logic\0{LIB}\0')
    capability = 'resource keep 1 view 0x8\n'
    section = 'invariant Flag W64 Good Good startGood\nstep keep Simple constantGood\n'
    combined = (f'architecture 2\nmodule A {stamp}\nproc keep 1 -----/-----\nflow keep plain\n'
                + capability + 'law startGood : forall (x : W64), Good x -> Good x\n' + section)
    run(combined, modules='A')
    mismatch = 'architecture contract differs; computed SHA256: '
    zero = '0' * 64
    response = run(combined + f'contract {zero}\n', modules='A', approval=zero, reject=mismatch)
    reviewed = response.split(mismatch)[1].split()[0]
    sealed = combined + f'contract {reviewed}\n'
    result = run(sealed, modules='A', approval=reviewed)
    for name in ('ArchResource_keep', 'ArchInvariant_Flag'):
        if result.count(f'checked {name} by term') != 1:
            raise AssertionError(result)
    for old, new in [(section, ''), (capability, ''), ('view 0x8', 'edit 0x8'), ('view 0x8', 'view 0x9')]:
        run(combined.replace(old, new), modules='A')
        run(sealed.replace(old, new), '--assembly-set', modules='A', approval=reviewed, reject=mismatch)
    run(sealed, '--assembly-set', modules='A', approval=reviewed)
    print('architecture invariant: coverage, initialization, preservation, unused peer and contract pins checked')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp).resolve())
