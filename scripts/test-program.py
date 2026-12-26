#!/usr/bin/env python3
"""Single-source Form contracts: check fresh builds, mutations and no-clobber failures."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / 'FormLang'
PRIOR = b'prior artifact'
MISSING = 'missing implementation proof'
COMPACT = ('--kind', 'form')


def copy_deps(work, name, root=LIB):
    dst = work / (name + '.form')
    if dst.exists():
        return
    src = root / dst.name
    shutil.copyfile(src if src.is_file() else LIB / dst.name, dst)
    for dep in re.findall(r'^import (\w+)$', dst.read_text(), re.M):
        copy_deps(work, dep, root)


def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def run(work, compiler, source, mode, markers='', reject=None):
    output = work / 'artifact'
    output.write_bytes(PRIOR)
    args = [compiler, *mode, source]
    if '--check' not in mode:
        args.append(output)
    p = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=120)
    log = p.stdout + p.stderr
    data = output.read_bytes()
    if reject is not None:
        assert p.returncode == 1 and reject in log, (args, reject, p.returncode, log[-400:])
        assert data == PRIOR, args
    else:
        assert p.returncode == 0, (args, log[-500:])
        assert (data == PRIOR if '--check' in mode else data not in (PRIOR, b'')), args
        for name in markers.split():
            assert 'checked ' + name + ' by term' in log.splitlines(), (args, name, log[-400:])
    return data


def prefix(work, compiler, unit, marker, count, globals_count, slot):
    # This is an independent calculation of what the host pins: ordered
    # kernel actions, not the spelling of the predicate or paths of imports.
    frame = run(work, compiler, LIB / (unit + '.form'), ['--proof-frame'], marker)
    actions = list(struct.iter_unpack('<QQ', frame[8:]))
    assert struct.unpack_from('<Q', frame)[0] == len(actions) == count
    assert sum(tag in (7, 8) for tag, arg in actions) == globals_count and actions[-1][0] == 7
    assert all(tag <= 20 and arg < 512 for tag, arg in actions)
    encoded = bytes(x for t, a in actions for x in (t + 32 * (a >> 8), a & 255))
    pin = f'{slot} ' + sha256(encoded).hexdigest()
    assert (ROOT / 'bootstrap/host.txt').read_text().splitlines().count(pin) == 1, pin
    return encoded


def large_word(work, compiler):
    # Conversion must not expand a syntactically equal occurrence of
    # val KBASE to 2**47 unary ticks.
    for name in ('X64', 'X64Word'):
        copy_deps(work, name)
    source = work / 'LargeWord.form'
    text = '''import X64
import X64Word
def Above : N -> Nat -> Prop := fun (k : N) (x : Nat) => Le (val k) x
theorem above (x : Nat) (h : Above KBASE x) : Above KBASE x := h
'''
    source.write_text(text)
    run(work, compiler, source, ['--check'], 'above')
    # Use an arbitrary base to check rejection at the other operand, not
    # exhaustion while comparing two unequal types at a closed large base.
    generic = replace(text.replace('KBASE', 'k'), 'above (x : Nat)', 'above (k : N) (x y : Nat)')
    source.write_text(generic)
    run(work, compiler, source, ['--check'], 'above')
    source.write_text(replace(generic, 'k x := h', 'k y := h'))
    run(work, compiler, source, ['--check'], reject='declaration above failed type checking')


def library(work, compiler):
    base = prefix(work, compiler, 'Program', 'Satisfies', 32466, 406, 764)
    result = prefix(work, compiler, 'ProgramResult', 'Returns', 32665, 410, 766)
    assert result.startswith(base)
    total = prefix(work, compiler, 'ProgramTotal', 'Finishes', 32765, 412, 768)
    assert total.startswith(result)
    bound = prefix(work, compiler, 'ProgramBound', 'Within', 33032, 424, 769)
    assert bound.startswith(total)
    for unit, markers in [
        ('Bound', 'prExactWithin prWithinFinishes prLoosen prDerivedWithin'),
        ('Budget', 'prUntilSound prUntilComplete prVisits prPrefix prNoBeyond prVisitBound '
                   'leAll_sound leAll_complete prReplayWithin prWithinReplay'),
        ('Result', 'returnsSatisfies'),
        ('Total', 'prHalt prBefore prReturnsFinish pcFinishes'),
        ('Charge', 'pcScalarLaw pcVectorLaw pcStep pcEdge pcComplete pcSound pcReturns'),
        ('Loop', 'loopDecrease loopInvariant loopCountExact'),
        ('Image', 'pr_decode_witness pr_get_append_left pr_get_append_right'),
        ('Scalar', 'prScAdd prScTaken prScFall prScNeighbors prScTooWide'),
        ('Vector', 'prVStart prVAlias prVBadSpan prVLoads prVStores'),
        ('Word', 'prWordVal prAddSplit prSubSound prSetMiss prStoreHit prLoadAlias'),
        ('Walk', 'prWalkAppend prWalkJoin prPathDet prFaultNoPath prSatisfiesPaths prPathsSatisfy'),
    ]:
        run(work, compiler, LIB / ('Program' + unit + 'Laws.form'), ['--check'], markers)


def programs(work, compiler):
    for unit, marker, fields in [
        ('Sum', 'sumCorrect', (1, 2, 0, 1)),
        ('Branch', 'branchCorrect', (6, 0, 0, 2, 1, 1, 0, 1)),
        ('Memory', 'storeCorrect', (4, 0, 1, 0)),
        ('Batch', 'batchCorrect', (16, 1, 0, 0, 19, 0, 0, 0)),
        ('Leaf', 'leafCorrect', (0, 7, 9, 0, 1, 6, 0, 7)),
    ]:
        data = run(work, compiler, LIB / ('Program' + unit + '.form'), COMPACT, marker)
        assert data == struct.pack('<' + 'Q' * len(fields), *fields), unit
    # Evaluate the real rows, not the specification. Both paths reach PC 2;
    # trying to fetch a second row after jumping to halt is a fault.
    for name, expected in [
        ('branchTaken', '(branchAt (succ (succ zero)) nz (mk (succ zero) zero zero (succ zero) zero))'),
        ('branchFall', '(branchAt (succ (succ zero)) (n1 nz) (mk (succ (succ zero)) zero zero (succ zero) zero))'),
        ('branchPastEnd', 'branchFault'),
    ]:
        value = subprocess.check_output([compiler, '--eval', LIB / 'ProgramBranch.form', name],
                                        cwd=work, text=True, timeout=120)
        assert value.strip() == expected, (name, value)
    direct, stack = [run(work, compiler, LIB / 'ProgramLeaf.form',
                         ['--object', 'leaf', '--return', '6', '--homes', place], 'leafCorrect')
                     for place in ('6:rax,7:r10', 'stack')]
    assert direct != stack and direct[:4] == stack[:4] == b'\x7fELF'
    for mode in (['--check'], ['--proof-frame'], ['--kind', 'serialized'], ['--kind', 'elf']):
        run(work, compiler, LIB / 'ProgramSum.form', mode, 'sumCorrect')

    copy_deps(work, 'ProgramResult')
    source = work / 'Subject.form'
    original = (LIB / 'ProgramSum.form').read_text()
    failed = 'declaration sumCorrect failed type checking'

    def bad(text, reason=failed, mode=COMPACT):
        source.write_text(text)
        run(work, compiler, source, mode, reject=reason)

    # Keep the type, proof and/or implementation unchanged as appropriate.
    for old, new in [('x + y', 'x + x'), ('x + y', 'x - y'), ('sum =', 'y ='),
                     ('prSet s two', 'prSet s one'), ('prAdd', 'prSub')]:
        bad(replace(original, old, new))
    fields = ['one', 'zero', 'zero', 'zero', 'zero']
    for i in range(len(fields)):
        wrong = fields.copy()
        wrong[i] = 'two' if i == 0 else 'one'
        bad(replace(original, 'mk ' + ' '.join(fields), 'mk ' + ' '.join(wrong)))
    for mode in (['--proof-frame'], ['--kind', 'elf'], ['--object', 'leaf', '--return', '2'],
                 ['--kind', 'form', '--unverified']):
        bad(replace(original, 'x + y', 'y + y'), mode=mode)
    for unit, op, mutant, marker in [
        ('Branch', '6 0 0 2', '6 1 0 2', 'branchCorrect'),
        ('Memory', '[address] = value', '[address] = address', 'storeCorrect'),
        ('Batch', 'copies = x', 'copies = copies', 'batchCorrect'),
    ]:
        src = (LIB / ('Program' + unit + '.form')).read_text()
        bad(replace(src, op, mutant), 'declaration ' + marker + ' failed type checking')

    # Valid terms about the wrong proposition cannot authorize publication.
    prefix, theorem = original.split('theorem sumCorrect')
    bad(prefix, MISSING)
    bad(prefix + 'def sumCorrect' + theorem, MISSING)
    bad(prefix + 'def Alias : ProgSpec -> ImageFold -> Prop := Satisfies\n' +
        'theorem sumCorrect' + theorem.replace('Satisfies', 'Alias'), MISSING)
    bad(prefix + 'def seen : ImageFold := @image\n' + 'theorem sumCorrect' + theorem, MISSING)
    for atom in ('@source', '@payload'):
        bad(prefix + 'def seen : (forall (B : Type2) (L : Type3), '
            '(B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L) := ' + atom + '\n' +
            'theorem sumCorrect' + theorem, MISSING)
    copy_deps(work, 'Ext')
    ax = replace(original, 'import Program', 'import Program\nimport Ext')
    bad(replace(ax, 'prStraight sumSpec', '''fun (s : ProgState) =>
  propext Truth Truth (fun (h : Truth) => h) (fun (h : Truth) => h)
    (fun (x : Prop) => prMeets (prDecode @image) s (sumSpec s)) (prStraight sumSpec s)'''), MISSING)

    # Both spec and implementation call prAdd, so this *does* type check.
    # Deny it as evidence because the instruction semantics have changed.
    base = work / 'ProgramBase.form'
    text = base.read_text()
    base.write_text(replace(text, 'prWord (nadd (prWord a)', 'prWord (nsub (prWord a)'))
    bad(original, MISSING)
    base.write_text(text)
    run(work, compiler, source, COMPACT, 'sumCorrect')
    interpreter = work / 'Program.form'
    text = interpreter.read_text()
    interpreter.write_text(text[:text.index('def Satisfies')] + '''def Satisfies : ProgSpec -> ImageFold -> Prop :=
  fun (spec : ProgSpec) (im : ImageFold) => forall (P : Prop), P -> P
''')
    bad(replace(original, 'prStraight sumSpec', 'fun (P : Prop) (h : P) => h'), MISSING)
    print('Form: source contracts, admission pin, logical prices and no-clobber rejections passed')


def results(work, compiler):
    copy_deps(work, 'Offset24')
    rgb = work / 'Offset24.form'
    mode = ['--object', 'rgb24', '--return', '4']
    run(work, compiler, rgb, mode, 'rgbCorrect')
    rgb.write_text(replace(rgb.read_text(), 'P 4 1 3', 'P 4 1 2'))
    run(work, compiler, rgb, mode, reject='declaration rgbCorrect failed type checking')

    source = work / 'Subject.form'
    original = (LIB / 'ResultSum.form').read_text()
    source.write_text(original)
    assert run(work, compiler, source, COMPACT, 'resultCorrect') == struct.pack('<4Q', 1, 2, 0, 1)

    def bad(text, reason=MISSING):
        source.write_text(text)
        run(work, compiler, source, COMPACT, reject=reason)

    bad(replace(original, 'x + y', 'x + x'), 'declaration resultCorrect failed type checking')
    # A true theorem about a different image, a renamed predicate, or an
    # ordinary definition is not evidence linking this executable.
    before, after = original.split('theorem resultCorrect')
    bad(before)
    bad(replace(before, 'x + y', 'x + x') + '''def other : ImageFold :=
  fun (W : Type2) (I : Type3) (e f : W -> W) (z : W)
    (row : W -> W -> W -> W -> I -> I) (end : I) => row (f z) (e (f z)) z (f z) end
theorem resultCorrect''' + after.replace('@image', 'other'))
    bad(before + 'def resultCorrect' + after)
    bad(before + 'def Alias : (ProgState -> ProgState) -> ImageFold -> Prop := Returns\n' +
        'theorem resultCorrect' + after.replace('Returns', 'Alias'))
    bad(before + 'def seen : ImageFold := @image\n' + 'theorem resultCorrect' + after)
    copy_deps(work, 'Ext')
    ax = replace(original, 'import ProgramResult', 'import ProgramResult\nimport Ext')
    bad(replace(ax, 'prStraight (prDerived expected @image)', '''propext Truth Truth
  (fun (h : Truth) => h) (fun (h : Truth) => h)
  (fun (x : Prop) => Returns expected @image) (prStraight (prDerived expected @image))'''))

    # Each mutant still proves the example. Neither a stale one-row bill
    # nor rebinding the predicate to a tautology may survive prefix admission.
    model = work / 'ProgramResult.form'
    text = model.read_text()
    model.write_text(replace(text, '(prActualBill (prDecode im) s)', '(mk one zero zero zero zero)'))
    bad(original)
    model.write_text(replace(text, 'Satisfies (prDerived expected im) im', 'forall (P : Prop), P -> P'))
    bad(replace(original, 'prStraight (prDerived expected @image)', 'fun (P : Prop) (h : P) => h'))
    model.write_text(text)
    branch = (LIB / 'ResultBranch.form').read_text()
    source.write_text(branch)
    data = run(work, compiler, source, COMPACT, 'bothPaths branchCorrect')
    assert data == struct.pack('<8Q', 6, 0, 0, 2, 1, 1, 0, 1)
    bad(replace(branch, '6 0 0 2', '6 1 0 2'), 'declaration branchCorrect failed type checking')

    # Finite, possibly repeating walks use a separate exact prefix. A
    # proof for a single successful step cannot stand in for termination.
    copy_deps(work, 'ProgramTotal')
    model = work / 'ProgramTotal.form'
    text = model.read_text()
    model.write_text(replace(text, 'prReach (prDecode im) zero s (expected s)', 'Truth'))
    bad(before.replace('import ProgramResult', 'import ProgramTotal') +
        'theorem fake : Finishes expected @image := fun (s : ProgState) => truth\n')
    model.write_text(text)
    copy_deps(work, 'ResultLoop')
    loop = (work / 'ResultLoop.form').read_text()
    source.write_text(loop)
    assert len(run(work, compiler, source, COMPACT, 'countdown resultLoop')) == 10 * 32
    bad(replace(loop, 'n = n - one', 'n = n + one'), 'declaration resultLoop failed type checking')
    print('Form: derived full-state results, admission, branches and all-input loop passed')


def charges(work, compiler):
    copy_deps(work, 'ProgramChargeScalar')
    scalar = work / 'ProgramChargeScalar.form'
    # Change just the static add tariff, not the real successful transition.
    scalar.write_text(replace(scalar.read_text(), '(neq op (n1 nz)) pcPlain\n', '(neq op (n1 nz)) pcRead\n'))
    run(work, compiler, scalar, ['--check'], reject='declaration pcScalarLaw failed type checking')

    copy_deps(work, 'ProgramLoopCost')
    loop = work / 'ProgramLoopCost.form'
    original = loop.read_text()
    run(work, compiler, loop, COMPACT, 'loopPriceExact loopVisitCount loopFor loopMeets')
    for old, new, marker in [
        ('n = n - one', 'n = n - n', 'loopMeets'),
        ('costAdd (loopLinear k) loopALU', 'loopLinear k', 'loopPriceExact'),
    ]:
        loop.write_text(replace(original, old, new))
        run(work, compiler, loop, COMPACT, reject=f'declaration {marker} failed type checking')
    print('Form: static charges and input-dependent loop bills passed')


def transfer(work, compiler):
    # Independent of the sample output tests: the two initialized vector
    # groups are both zero. A wrong source can only be detected by tying
    # the actual operand to the decoded operation.
    roots = ROOT / 'scripts/kernel/machine'
    for unit, markers, old, new, theorem in [
        ('ProgramSysVExample', 'sysExample sysExampleRows sysExampleProgram',
         'prStep (prCons (prRow nz nz nz nz)', 'prStep (prCons (prRow nz (n1 nz) nz nz)', 'sysExample'),
        ('ProgramMixedExample', 'pmExampleSource',
         'nz (n1 nz) nz) prNil', 'nz nz nz) prNil', 'pmExampleSource'),
    ]:
        source = work / (unit + '.form')
        copy_deps(work, unit, roots)
        original = source.read_text()
        run(work, compiler, source, ['--check'], markers)
        source.write_text(replace(original, old, new))
        run(work, compiler, source, ['--check'], reject=f'declaration {theorem} failed type checking')
    print('Form: row-to-machine evidence rejected wrong SysV and equal-valued vector operands')


def procedures(work, compiler):
    example = ROOT / 'examples/flow'
    text = (example / 'Count.form').read_text()
    profile = (example / 'Model.form').read_text()
    suffix = profile.split('\n', 2)[-1]
    source, model = work / 'Count.form', work / 'Model.form'

    def sealed(src, body):
        # Mutations must go through the generated proofs, not just the hashes.
        source.write_text(src)
        stamp = sha256(b'Count\0' + src.encode() + b'\0').hexdigest()
        model.write_text(f'architecture 2\nmodule Count {stamp}\n' + body)
        return ['--architecture', '2:' + sha256(model.read_bytes()).hexdigest() + ' Count']

    pin = sealed(text, suffix)
    assert profile == model.read_text()
    markers = 'ArchSpec_count ArchFlow_count ArchRun_count ArchRun_count_loop ArchFlow_count_loop countPrice'
    for mode in ('--assembly', '--check', '--proof-frame'):
        data = run(work, compiler, source, [mode, *pin], markers)
        if mode == '--assembly':
            instructions = [s for s in data.splitlines() if s and not s.startswith(b'.') and not s.endswith(b':')]
            assert len(instructions) == 4 + 4 + 5 + 3, instructions
    for old, new in [('(t (again x))', '(again x)'), ('(t (ret x))', '(ret x)'),
                     ('(t (again (plus x (n 0x1))))', '(again (plus x (n 0x1)))')]:
        pin = sealed(replace(text, old, new), suffix)
        run(work, compiler, source, ['--assembly', *pin], reject='declaration countPrice failed type checking')
    pin = sealed(replace(text, 'x = x + 1', 'x = x + 2'), suffix)
    run(work, compiler, source, ['--proof-frame', *pin], reject='declaration ArchFlow_count_loop failed type checking')
    for wrong in ('@image', '(ret x1', 'ret x1)', 'ret x1 #', 'j1 x1; def bad', 'ArchBody_count', 'ArchRun_count'):
        pin = sealed(text, replace(suffix, 'flow count : j1 x1', 'flow count : ' + wrong))
        run(work, compiler, source, ['--assembly', *pin], reject='')

    # A callee, an address, and a read share the generated handler spine.
    calls = '''system implements Model
space buf 16
proc read x
local p v
p = addr buf
v = load8 p 1
v = call add v x
return v
end
proc add x y
x = x + y
return x
end
'''
    flows = '''proc read 1 r-a--/r-a-- add
flow read buf : read8 g1 (n 0x1) (fun (v : V) => c1 v x1 (fun (z : V) => ret z))
proc add 2 -----/-----
flow add : ret (plus x1 x2)
'''
    pin = sealed(calls, flows)
    run(work, compiler, source, ['--assembly', *pin], 'ArchRun_read ArchFlow_read ArchFlow_add')
    for wrong in [replace(calls, 'add v x', 'add x v'), replace(calls, 'p 1', 'p 2')]:
        pin = sealed(wrong, flows)
        run(work, compiler, source, ['--assembly', *pin], reject='declaration ArchFlow_read failed type checking')

    # Change only the emitter: a semantically neutral extra instruction in
    # the loop body must invalidate the original bill. No hard-coded tariff.
    boot = shutil.copytree(ROOT / 'bootstrap', work / 'bootstrap')
    host = boot / 'host.txt'
    plans = host.read_text()
    mutant = work / 'mutant'
    pin = sealed(text, suffix)

    def rebuild():
        subprocess.run([compiler, '--rebuild', mutant], cwd=work, timeout=150, check=True, stdout=subprocess.PIPE)

    add = '783 qO so_A qN'
    host.write_text(replace(plans, add, '783 qO so_A (qO so_v qN)'))
    rebuild()
    run(work, mutant, source, ['--assembly', *pin], reject='declaration countPrice failed type checking')
    extra = replace(text, '(again (plus x (n 0x1)))', '(t (again (plus x (n 0x1))))')
    pin = sealed(extra, suffix)
    data = run(work, mutant, source, ['--assembly', *pin], markers)
    assert b'\nnop\n' in data
    # Equal cost is not enough. The first input is a local, so even a
    # change to its unused literal alternative must invalidate the law.
    pin = sealed(text, suffix)
    inputs = '782 qC so_k so_l (qE so_b so_c qN)'
    mismatch = 'undeclared or mismatched architecture call or procedure'
    # B selects the '=' token, which fails earlier during expansion.
    for old, new, error in [
        (add, '783 qO so_0 qN', mismatch),
        (inputs, inputs.replace('qC', 'qB'), 'invalid or excessive x86-64 assembly expansion'),
        (inputs, inputs.replace('so_l', 'so_c'), mismatch),
    ]:
        host.write_text(replace(plans, old, new))
        rebuild()
        run(work, mutant, source, ['--assembly', *pin], reject=error)

    # Keep opcode A and its reference pattern, but render %rdx for %rcx.
    host.write_text(plans)
    procs = boot / 'procs.form'
    procs.write_text(replace(procs.read_text(), 'copy_byte:\n[q] = low',
                             'copy_byte:\nif high != 65 goto emit_byte\nif low != 99 goto emit_byte\n'
                             'low = 100\nemit_byte:\n[q] = low'))
    rebuild()
    run(work, mutant, source, ['--assembly', *pin], reject='invalid, cyclic or excessive architecture flow')
    print('Form: procedure paths, calls, inline boundaries and emitted-instruction pricing passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', nargs='?', type=Path, default=ROOT / 'form')
    compiler = parser.parse_args().compiler.resolve(strict=True)
    for group in (large_word, library, programs, results, charges, procedures, transfer):
        with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
            group(Path(directory), compiler)
