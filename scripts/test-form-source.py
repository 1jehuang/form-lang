"""Exercise the .form proof path via the real compiler, checker and publication."""
from hashlib import sha256
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def declarations(text):
    return sum(line.lstrip().startswith(('theorem ', 'def ')) for line in text.splitlines())


def flow_cases(case, start, header, tmp):
    # Profile order differs from execution order for both calls and addresses.
    source = 'import Words\n' + header + '''space src 16
space dst 16
proc move x y
local p q saved z
p = addr src
q = addr dst
saved = load16 p 2
z = x + 7
call first z y
z = call second saved x
if z >= y goto skip
store32 q z 4
return saved
skip:
return x
end

def Route (V R : Type1) (lit : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)
    (g f : V -> V -> (V -> R) -> R) (out inp a b : V) : R :=
  read16 inp (lit 0x2) (fun (old : V) =>
    f (plus a (lit 0x7)) b (fun (unused : V) =>
      g old a (fun (v : V) =>
        lt v b (write32 out (lit 0x4) v (ret old)) (ret a))))
'''
    row = 'flow move Route dst src\n'
    profile = (start + 'proc move 2 rwa-- second first\n' + row +
               'module B -\nproc first 2 -----\nproc second 2 -----\n')
    failed = b'declaration ArchFlow_move failed type checking'
    for mode in ('--check', '--proof-frame', '--assembly'):
        case(source, profile, mode)
        case(source.replace('first z y', 'first y z'), profile, mode, reject=failed)

    renamed = source.replace('saved', 'lit').replace('skip', 'done')
    case(renamed.replace('z = x + 7', 'z = 0x7\nz = x + z'), profile)
    for old, new in [('x + 7', 'x + 8'), ('x + 7', 'x * 7'), ('load16', 'load8'),
                     ('store32', 'store64'), ('q z 4', 'q z 8'), ('q z 4', 'p z 4'),
                     ('z >= y', 'y >= z'), ('z >= y', 'z == y'), ('return x', 'return y'),
                     ('return saved', 'return z'), ('lt v b', 'eq v b'),
                     ('call first z y\nz = call second', 'call second z y\nz = call first')]:
        case(source.replace(old, new), profile, '--check', reject=failed)
    case(source, profile.replace('dst src', 'src dst'), '--check', reject=failed)
    for bad in ('flow move', 'flow  move Route dst src', 'flow absent Route dst src',
                'flow move Route dst dst', row.strip() + '\n' + row.strip(),
                'flow move ArchBody_move dst src'):
        case(source, profile.replace(row, bad + '\n'), '--check', reject=True)
    for prefix in ('ArchSig_', 'ArchBody_', 'ArchFlow_'):
        case(source.replace('Route', prefix + 'move'), profile.replace('Route', prefix + 'move'),
             '--check', reject=True)
    loop = source.replace('if z', 'again:\nif z').replace('skip:\nreturn x', 'skip:\ngoto again')
    case(loop, profile, '--check', reject=True)
    cut_cases(case, start, header, tmp)


def cut_cases(case, start, header, tmp):
    # Entry falls through. Backedges pass the *new* x and y; the call
    # reads the old x even though it assigns to x. The done edge exits.
    run = 'import Words\n' + header + '''const last 18446744073709551615
proc run x y
again:
if y == 0 goto done
x = call tick x y last 3 4 5
y = y - 1
goto again
done:
return x
end
'''
    operators = '''(V R : Type1) (n : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)'''
    args = operators + '''
    (tick : V -> V -> V -> V -> V -> V -> (V -> R) -> R)
    (next : V -> V -> R) (a b : V) : R :='''
    run += f'''def Enter {args} next a b
def Step {args}
  eq b (n 0x0) (ret a) (tick a b (n 0xffffffffffffffff) (n 0x3) (n 0x4) (n 0x5)
    (fun (value : V) => next value (sat b (n 0x1))))
'''
    cut = 'cut run again Step x y\n'
    first = 'flow run Enter\n'
    profile = start + 'proc run 2 ----- tick\n' + first + cut + 'module B -\nproc tick 6 -----\n'
    fail = b'declaration ArchFlow_run_again failed type checking'
    for mode in ('--check', '--proof-frame', '--assembly'):
        case(run, profile, mode)
        case(run.replace('y - 1', 'y -% 1'), profile, mode, reject=fail)
    for old, new in [('x y last 3 4 5', 'x y last 3 5 4'), ('== 0', '!= 0'),
                     ('return x', 'return y'), ('09551615', '09551614'),
                     ('next value', 'next a')]:
        case(run.replace(old, new), profile, '--check', reject=fail)
    case(run, profile.replace('Step x y', 'Step y x'), '--check',
         reject=b'declaration ArchFlow_run failed type checking')
    for bad in ('', cut + cut, 'cut run again Step x\n', 'cut run again Step x x\n',
                'cut run again Step x z\n', 'cut run nope Step x y\n',
                'cut run again ArchBody_run_again x y\n'):
        case(run, profile.replace(cut, bad), '--check', reject=True)
    case(run, profile.replace(first + cut, cut + first), '--check', reject=True)
    case(run.replace('return x', 'return x\nnever:\ngoto never'), profile, '--check', reject=True)

    # Even if the builder has accepted a new profile digest, both the
    # caller AND its dependency must still have declared behavior. A
    # module's own lowering checks that its evidence is actually true.
    peer = ('import Words\n' + header + 'const unit 1\nproc tick a b c d e f\nreturn f\nend\n'
            + f'def Last {operators} (a b c d e f : V) : R := ret f\n')
    words = (ROOT/'scripts/kernel/Words.form').read_bytes()

    def stamp(name, text):
        return sha256(f'{name}\0{text}\0Words\0'.encode() + words + b'\0').hexdigest()

    a, b = stamp('A', run), stamp('B', peer)
    sealed = (profile.replace('architecture 1', 'architecture 2')
              .replace('module A -', f'module A {a}').replace('module B -', f'module B {b}')
              .replace('-----', '-----/-----') + 'flow tick Last\n')
    # Strict closure checks every peer, even when only A emits a frame.
    pin = sha256(sealed.encode()).hexdigest() + ' A B'
    sibling = tmp/'B.form'
    sibling.write_text(peer.replace('return f', 'return e'))
    case(run, sealed, '--proof-frame', pin=pin, reject=b'architecture source closure differs')
    sibling.unlink()
    case(run, sealed, '--proof-frame', pin=pin, reject=b'could not read regular source file')
    sibling.write_text(peer)
    for name, text in [('A', run), ('B', peer)]:
        case(text, sealed, '--proof-frame', name=name, pin=pin)
        for skip in (first + cut, 'flow tick Last\n', '-----/'):
            reduced = sealed.replace(skip, '')
            for mode in ('--check', '--assembly', '--proof-frame'):
                case(text, reduced, mode, name=name,
                     pin=sha256(reduced.encode()).hexdigest() + ' A B',
                     reject=b'architecture 2 requires')
    for bad in (sealed.replace(a, '-'), sealed.replace(b, '-'),
                sealed.replace('architecture 2', 'architecture 20'),
                sealed.replace('architecture 2', 'architecture 3')):
        case(run, bad, '--check', reject=True)
    stale = peer.replace('return f', 'return e')
    case(stale, sealed.replace(b, stamp('B', stale)), '--proof-frame', name='B',
         reject=b'declaration ArchFlow_tick failed type checking')

    # The build pins the required dialect as well as the profile digest.
    # A v1 profile with an updated hash and no dependency model still
    # checks as a partial project, but cannot be submitted as complete.
    def request(profile):
        return '2:' + sha256(profile.encode()).hexdigest() + ' A B'

    downgraded = sealed.replace('architecture 2', 'architecture 1').replace('flow tick Last\n', '')
    case(peer, downgraded, name='B', pin=request(downgraded)[2:])
    for mode in ('--check', '--assembly', '--proof-frame'):
        case(peer, sealed, mode, name='B', pin=request(sealed))
        case(peer, downgraded, mode, name='B', pin=request(downgraded),
             reject=b'architecture 2 requires')
    for prefix in ('1:', '02:', '3:', '2::'):
        case(run, sealed, '--check', pin=prefix + request(sealed)[2:], reject=True)

    # Neither order of trust/proc rows can authorize a raw sibling in a
    # modeled module. Check this also from an *unmodified* caller.
    mixed = peer.replace('proc tick', 'machine .text\nmachine fk_0_extra:\nmachine ret\nproc tick')
    for before in (True, False):
        plan = sealed.replace(b, stamp('B', mixed))
        trust = 'trust extra 0\n'
        plan = plan.replace('proc tick', trust + 'proc tick') if before else plan + trust
        case(mixed, plan.replace('architecture 2', 'architecture 1'), name='B')
        # A syntactically complete assumption still cannot authorize mixed modules.
        plan = plan.replace(trust, 'trust extra 0 assume ArchReady ArchNone ArchNone ArchAny ArchAny\n')
        case(mixed, plan, name='B', pin=request(plan), reject=b'architecture 2 requires')
        case(run, plan, '--proof-frame', pin=request(plan), reject=b'architecture 2 requires')

    # Two cuts, one carrying no slots. The else edge enters a second cut
    # even when the first edge has bound the live-in under a local name.
    zero = 'import Words\n' + header + '''const unit 1
proc once x
local v
if x == 0 goto reset
v = x
goto out
reset:
v = unit
out:
return v
end
'''
    args = operators + ' (clear : R) (exit : V -> R)'
    zero += f'''def Begin {args} (a : V) : R := eq a (n 0x0) clear (exit a)
def Reset {args} : R := exit (n 0x1)
def End {args} (v : V) : R := ret v
'''
    plan = start + 'proc once 1 -----\nflow once Begin\ncut once reset Reset\ncut once out End v\n'
    case(zero, plan)
    case(zero.replace('v = unit', 'v = x'), plan, '--check', reject=True)
    case(zero.replace('v = unit', 'v = 0'), plan, '--check',
         reject=b'declaration ArchFlow_once_reset failed type checking')


def word_relation_cases(case, header):
    # Re-pin both the source and the profile. The implementation selects x,
    # the specification selects y. Both witnesses type-check in isolation.
    words = (ROOT/'scripts/kernel/Words.form').read_text().splitlines()
    word_type, = (line for line in words if line.startswith('def W64 '))
    source = (header + 'word choose x y where return x\n' + word_type + '\n'
              'def spec (x y : W64) : W64 := y\n')
    for relation, proof in [
        ('def WSame (a b : W64) : Prop := forall (P : Prop), P -> P',
         'fun (P : Prop) (h : P) => h'),
        ('def wPack (a : W64) : W64 := 0x0\n'
         'def WSame (a b : W64) : Prop := forall (P : W64 -> Prop), P (wPack a) -> P (wPack b)',
         'fun (P : W64 -> Prop) (h : P (wPack x)) => h'),
    ]:
        text = (source + relation + '\n'
                'theorem bogus (x y : W64) : WSame (choose x y) (spec x y) := ' + proof + '\n')
        stamp = sha256(f'A\0{text}\0'.encode()).hexdigest()
        profile = (f'architecture 2\nmodule A {stamp}\nproc choose 2 -----/-----\n'
                   'result choose spec bogus\n')
        pin = '2:' + sha256(profile.encode()).hexdigest() + ' A'
        for mode in ('--check', '--proof-frame', '--assembly'):
            case(text, profile, mode, pin=pin, reject=b'declaration ArchResult_choose failed type checking')


def architecture_cases(tmp):
    model, out = tmp/'Model.form', tmp/'artifact'
    header = 'system implements Model\n'
    start = 'architecture 1\nmodule A -\n'

    def digest(text):
        return sha256(text.encode()).hexdigest()

    def case(text, profile, mode='--assembly', *, name='A', pin=None, reject=False):
        source = tmp/f'{name}.form'
        source.write_bytes(text.encode())
        model.write_bytes(profile.encode())
        out.write_bytes(b'prior')
        args = [ROOT/'form', mode]
        if pin is not None:
            args.extend(['--architecture', pin])
        # Partial profiles test individual obligations, not complete linkage.
        if (profile.startswith('architecture 1\n') and mode != '--port'
                and not (pin or '').startswith('2:')):
            args.append('--unverified')
        args.append(source)
        if mode != '--check':
            args.append(out)
        result = subprocess.run(args, capture_output=True, timeout=45)
        data = out.read_bytes()
        if reject:
            assert result.returncode == 1 and data == b'prior', (text, profile, result)
            if isinstance(reject, bytes):
                assert reject in result.stderr, result
        else:
            assert result.returncode == 0, (text, profile, result)
            if mode != '--check':
                assert data not in (b'', b'prior'), result
            return data

    # Each statement must fit its own bit and fail without it in the checker.
    for statement, mask in [('z = load8 x', 'r----'), ('store64 x z', '-w---'),
                            ('z = addr cell', '--a--'), ('z = x / 2', '---d-'),
                            ('z = x % 2', '---d-')]:
        body = header + f'space cell 8\nproc leaf x\nlocal z\nz = x\n{statement}\nreturn z\nend\n'
        case(body, start + f'proc leaf 1 {mask}\n')
        case(body, start + 'proc leaf 1 -----\n', reject=b'declaration ArchProc_leaf failed type checking')

    proof = 'theorem Bound (P : Prop) (h : P) : P := h\n'
    law = 'law Bound : forall (P : Prop), P -> P\n'
    caller = header + 'proc foo x\nlocal call\ncall = call bar x\nreturn call\nend\n' + proof
    callee = header + 'proc bar x\nlocal y\ny = load64 x\nreturn y\nend\n'
    row = 'proc foo 1 r---- bar\n'
    profile = start + row + law + 'module B -\nproc bar 1 r----\n'
    case(callee, profile, name='B')
    split = start + 'proc foo 1 -----/r---- bar\n' + law + 'module B -\nproc bar 1 r----/r----\n'
    case(caller, split)
    case(callee, split, name='B')
    case(callee, split.replace('r----/', '-----/'), name='B',
         reject=b'declaration ArchLocal_bar failed type checking')

    (tmp/'Words.form').write_bytes((ROOT/'scripts/kernel/Words.form').read_bytes())
    flow_cases(case, start, header, tmp)
    word_relation_cases(case, header)
    # Reflected words are the entire program; no placeholder data or proc.
    words = 'import Words\n' + header
    results = start
    for n in range(1, 7):
        args = ' '.join('abcdef'[:n])
        words += (f'word pick{n} {args} where return {args[-1]}\n'
                  f'def spec{n} ({args} : W64) : W64 := {args[-1]}\n'
                  f'theorem eqn{n} ({args} : W64) : WSame (pick{n} {args}) (spec{n} {args}) := by rfl\n')
        results += f'proc pick{n} {n} -----/-----\nresult pick{n} spec{n} eqn{n}\n'
    words += 'theorem other (a b : W64) : WSame a a := by rfl\n'
    case(words, results)
    word_hash = digest(f'A\0{words}\0Words\0' + (tmp/'Words.form').read_text() + '\0')
    strict = results.replace(start, f'architecture 2\nmodule A {word_hash}\n')
    # Exercise both the pinned read and automatic closure sealing, which
    # rechecks the peer even when the root never calls it.
    peer = words.replace('pick', 'fetch')
    (tmp/'C.form').write_text(peer)
    peer_hash = digest(f'C\0{peer}\0Words\0' + (tmp/'Words.form').read_text() + '\0')
    sized = strict + 'law other : forall (a b : W64), WSame a a\n'
    sized += results.replace(start, f'module C {peer_hash}\n').replace('pick', 'fetch')
    # Keep the former boundary as a valid case alongside the current cap.
    limit = 640 * 1024
    template = sized
    for size in (136 * 1024, 192 * 1024, limit):
        sized = template.replace('WSame a', 'WSame' + ' ' * (size - len(template)) + ' a', 1)
        assert len(sized.encode()) == size
        pin = '2:' + digest(sized) + ' A C'
        case(words, sized, '--proof-frame', pin=pin)
        # Implicit sealing must cover the same complete profile.
        case(words, sized, '--assembly')
    case(words, sized, '--proof-frame', pin='2:' + digest(strict) + ' A C', reject=True)
    over = sized.replace('WSame ', 'WSame  ', 1)
    assert len(over.encode()) == limit + 1
    case(words, over, '--proof-frame', pin='2:' + digest(over) + ' A C', reject=True)
    case(words, over, '--assembly', reject=True)
    case(words, strict)
    case(words, strict.replace('result pick1 spec1 eqn1\n', ''), reject=b'architecture 2 requires')
    case(words, results + 'flow pick1 spec1\n', reject=True)
    case(words, results.replace('eqn2', 'other'),
         reject=b'declaration ArchResult_pick2 failed type checking')
    case(words.replace('return b', 'return a'), results, reject=True)
    case(words, results.replace('result pick2 spec2 eqn2\n', ''), reject=True)
    case(words, results + 'result absent spec2 eqn2\n', reject=True)
    ordinary = words.replace(header, header + 'proc plain x\nreturn x\nend\n')
    regular = results + 'proc plain 1 -----/-----\n'
    case(ordinary, regular)
    case(ordinary, regular + 'result plain spec1 eqn1\n', reject=True)

    for mode in ('--assembly', '--proof-frame', '--check'):
        case(caller, profile, mode)
        case(caller, profile.replace('foo 1 r', 'foo 1 -'), mode,
             reject=b'declaration ArchProc_foo failed type checking')
        case(caller, profile.replace('P -> P', 'P'), mode,
             reject=b'declaration ArchLaw_Bound failed type checking')

    for bad in (profile[:-1], profile + '\n', profile + '# comment\n',
                profile.replace('module A', 'module  A'), profile.replace('r----', '-r---'),
                profile.replace(row, ''), profile.replace(row, row.replace(' bar', '')),
                profile.replace(row, row.replace(' bar', ' bar bar')),
                profile.replace('bar 1', 'bar 2'), profile.replace('bar 1', 'foo 1')):
        case(caller, bad, reject=True)
    for bad in (caller.replace('system ', 'system  '), caller.replace('implements ', 'implements\t'),
                caller.replace(proof, ''), caller + proof.replace('Bound', 'ArchProc_foo'),
                caller + proof.replace('Bound', 'ArchLaw_Bound')):
        case(bad, profile, reject=True)

    # Pin the resolver snapshot, not just the root or the erased assembly.
    dep = tmp/'Evidence.form'
    dep.write_text(proof)
    imported = 'import Evidence\n' + caller.replace(proof, '')
    a = digest(f'A\0{imported}\0Evidence\0{proof}\0')
    b = digest(f'B\0{callee}\0')
    partial = profile.replace('module A -', f'module A {a}')
    pinned = partial.replace('module B -', f'module B {b}')
    pin = digest(pinned)
    (tmp/'B.form').write_text(callee)
    assembly = case(imported, pinned, pin=pin)
    case(callee, pinned, name='B', pin=pin)
    assert case(imported, pinned, pin=pin + ' A B') == assembly
    for plan in (' B A', ' A', ' A B C', ' A A', ' A B '):
        case(imported, pinned, pin=pin + plan, reject=True)
    case(imported, partial, pin=digest(partial), reject=True)
    for bad in ('0' * 64, pin.upper(), pin[:-1]):
        case(imported, pinned, pin=bad, reject=True)
    for bad in (imported.replace(header, 'system\n'), proof):
        case(bad, pinned, pin=pin, reject=True)
    case(imported, pinned, '--port', pin=pin, reject=True)
    dep.write_text(proof + '\n')
    assert case(imported, profile) == assembly
    case(imported, pinned, pin=pin, reject=True)

    machine = 'machine .text\nmachine fk_1_raw:\nmachine ret\n'
    raw = header + machine + 'proc wrap x\ncall raw x\nreturn x\nend\n'
    trusted = start + 'trust raw 1\nproc wrap 1 rwadm raw\n'
    bound = trusted.replace('A -', 'A ' + digest(f'A\0{raw}\0'))
    case(raw, bound, pin=digest(bound))
    raw_flow = bound + 'flow raw Route\n'
    case(raw, raw_flow, pin=digest(raw_flow), reject=True)
    for wrong in ('fk_0_raw', 'fk_1_other', 'raw'):
        mismatch = raw.replace('fk_1_raw', wrong)
        case(mismatch, trusted.replace('A -', 'A ' + digest(f'A\0{mismatch}\0')), reject=True)
    without = raw.replace(machine, '')
    case(without, trusted.replace('A -', 'A ' + digest(f'A\0{without}\0')), reject=True)
    case(raw, trusted, reject=True)
    case(raw, bound.replace('rwadm', 'rwad-'), reject=b'declaration ArchProc_wrap failed type checking')
    case(header + machine + proof, start + law, reject=True)
    print('PASS: native architecture evidence, transitive effects, trust and closure pins')


def data_cases(check, native):
    # Compare all five generated declarations to an independent spelling,
    # including the pointwise induction hypothesis at the CHILD index.
    family = '''inductive Hop (I : Type) : I -> Type1 where
  | edge (i j : I) (children : I -> Hop I j) : Hop I i
'''
    explicit = '''def Hop (I : Type) (i : I) : Type1 :=
  forall (R : I -> Type), (forall (a b : I), (I -> R b) -> R a) -> R i
def Hop_edge (I : Type) (i j : I) (children : I -> Hop I j) : Hop I i :=
  fun (R : I -> Type) (edge : forall (a b : I), (I -> R b) -> R a) =>
    edge i j (fun (x : I) => children x R edge)
def Hop_fold (I : Type) (i : I) (v : Hop I i) (R : I -> Type)
    (edge : forall (a b : I), (I -> R b) -> R a) : R i := v R edge
def Hop_valid (I : Type) (i : I) (v : Hop I i) : Prop :=
  forall (P : forall (a : I), Hop I a -> Prop),
    (forall (a b : I) (f : I -> Hop I b), (forall (x : I), P b (f x)) -> P a (Hop_edge I a b f)) -> P i v
def Hop_valid_edge (I : Type) (i j : I) (children : I -> Hop I j)
    (h : forall (x : I), Hop_valid I j (children x)) : Hop_valid I i (Hop_edge I i j children) :=
  fun (P : forall (a : I), Hop I a -> Prop)
    (edge : forall (a b : I) (f : I -> Hop I b), (forall (x : I), P b (f x)) -> P a (Hop_edge I a b f)) =>
    edge i j children (fun (x : I) => h x P edge)
'''
    assert native(family, '--proof-frame') == native(explicit, '--proof-frame')
    for bad in ('Hop I j -> I', '(Hop I j -> I) -> I', 'I -> Hop I', 'I -> Hop j i',
                'I -> Hop I j i', 'I -> Hop I (Hop I j)', 'I -> Hop I children',
                'I -> Hop I __fk_ia', 'I -> Hop I Hop_fold', 'I -> Hop I (j',
                'I -> ' * 27 + 'Hop I j'):
        check(family.replace('I -> Hop I j', bad), 'type constructor declaration')
    check(family.rstrip() + ' children', 'type constructor declaration')
    check(family.replace('Hop I i', 'Hop I (children i)'), 'type constructor declaration')
    check(family.replace('I -> Hop I j', 'I -> ' * 26 + 'Hop I j'), imported=5)

    def fixed(n):
        names = ' '.join(f'A{i}' for i in range(n))
        return f'inductive Many ({names} : Type) : Type1 where | mk : Many {names}'

    def indexed(n):
        names = ' '.join(f'i{i}' for i in range(n))
        return ('inductive Wide (I : Type) : ' + 'I -> '*n +
                f'Type1 where | mk ({names} : I) : Wide I {names}')

    for family_at, limit in ((fixed, 64), (indexed, 26)):
        check(family_at(limit), imported=5)
        check(family_at(limit + 1), 'type constructor declaration')

    # Nested recursion by changing the element type. Pair is itself a
    # checked family, not an assumed functor or a runtime representation.
    nested = '''inductive Pair (A : Type1) : Type1 where | mk (x y : A) : Pair A
inductive Perfect : Type1 -> Type2 where
  | leaf (A : Type1) (x : A) : Perfect A
  | grow (A : Type1) (rest : Perfect (Pair A)) : Perfect A
theorem paired (A : Type1) (x y : A) : Perfect_valid A (Perfect_grow A (Perfect_leaf (Pair A) (Pair_mk A x y))) :=
  Perfect_valid_grow A (Perfect_leaf (Pair A) (Pair_mk A x y)) (Perfect_valid_leaf (Pair A) (Pair_mk A x y))
'''
    check(nested, imported=12)
    check(nested.replace('rest : Perfect (Pair A)', 'rest : Perfect A'), 'paired failed type checking')
    counted = '''def Count : Type2 := forall (X : Type1), (X -> X) -> X -> X
inductive Stage : Count -> Type2 where | start : Stage 0 | tick (s : Stage 0) : Stage 1
theorem one : Stage_valid 1 (Stage_tick Stage_start) := Stage_valid_tick Stage_start Stage_valid_start
'''
    check(counted, imported=7)
    check(counted.replace('Stage_valid 1', 'Stage_valid 0'), 'one failed type checking')
    check(counted.replace('Stage 1', 'Stage 65536'), 'type constructor declaration')
    check('''inductive Sized (I A : Type) (z : I) (next : I -> I) : I -> Type1 where
  | empty : Sized I A z next z
  | add (i : I) (x : A) (xs : Sized I A z next i) : Sized I A z next (next i)
inductive Many (A B : Type) : Type1 where
  | leaf (x : A) : Many A B
  | fork (l : A -> B -> Many A B) (r : Many A B) (msg : (A -> B) -> B) : Many A B
''', imported=14)

    dialogue = (ROOT/'examples/dialogue.form').read_text()
    check(dialogue, imported=7)
    check(dialogue.replace('ih answer', 'ih s'), 'reaches failed type checking')
    check(dialogue.replace('Dialogue_valid_done I A k', 'Dialogue_valid_done I A i'),
          'single failed type checking')
    program = 'registers x y result\nresult = x + y\n'
    linked = program + 'theorem sum : out2 = in0 + in1 by affine\n'
    for options in (('--kind', 'elf'), ('--kind', 'serialized'), ('--kind', 'rows'),
                    ('--object', 'sum', '--return', '2')):
        # Unrelated indexed proofs cannot vouch for the addition.
        native(program + dialogue, *options, error='missing implementation proof')
        assert native(linked + dialogue, *options) == native(linked, *options)
    print('PASS: indexed Church folds, pointwise validity, changing type indices and erasure')


def sharing_cases(native):
    # An ordinary global, not a copy of its entire body, at unchanged
    # universes. The old expander exceeded 524288 actions by layer 13.
    chain = 'theorem t0 (A : Sort{u}) (P : Prop) (h : P) : P := h\n'
    for i in range(1, 65):
        chain += (f'theorem t{i} (A : Sort{{u}}) (P : Prop) (h : P) : P := '
                  f't{i-1}.{{u}} A P (t{i-1}.{{u}} A P h)\n')
    frame = native(chain, '--proof-frame')
    assert frame == native(chain.replace('.{u}', ''), '--proof-frame')
    assert struct.unpack_from('<Q', frame)[0] == 23 + 64*35
    # v changes, but the referenced subtree only uses u. Conversely,
    # a changed u must propagate even through an indirect reference.
    outer = '''theorem wrap (A : Sort{u}) (B : Sort{v}) (P : Prop) (h : P) : P := t64 A P h
theorem use (A : Sort{u}) (P : Prop) (h : P) : P := wrap.{u,1} A Prop P h
'''
    native(chain + outer, '--proof-frame')
    native(chain + outer.replace('u,1', 'u,0'), '--proof-frame', error='use failed type checking')
    sparse = '''def pick {A : Sort{v}} {B : Sort{z}} (x : A) (y : B) : A := x
def use (A : Sort{v}) (B : Sort{z}) (x : A) (y : B) : A := pick.{v,z} x y
'''
    assert native(sparse, '--proof-frame') == native(sparse.replace('.{v,z}', ''), '--proof-frame')
    native(sparse.replace('.{v,z}', '.{z,v}'), '--proof-frame', error='use failed type checking')
    native(sparse.replace('.{v,z}', '.{v}'), '--proof-frame', error='invalid term syntax')
    print('PASS: identity and partial specialization share unchanged checked globals')


def main(tmp):
    architecture_cases(tmp)
    source, output = tmp/'test.form', tmp/'out'

    def run(text, error=None, kind='elf'):
        source.write_text(text)
        output.write_bytes(b'prior')
        args = [ROOT/'form', source, output, '--kind', kind]
        # Erasure comparisons also compile the bare instruction stream.
        if 'by affine' not in text:
            args.append('--unverified')
        result = subprocess.run(args, capture_output=True, text=True, timeout=45)
        if error:
            assert result.returncode == 1 and error in result.stderr, result
            assert output.read_bytes() == b'prior'
        else:
            assert not result.returncode, result
            assert result.stdout.count('checked ') == declarations(text), result
            return output.read_bytes()

    sample = (ROOT/'examples/double.form').read_text()
    assert run(sample) == run(sample.split('theorem')[0])
    run('S L 26 18446744073709551615 S L 0 1 P 26 26 0\n'
        'theorem wrap : out26 = 0 by affine')
    run('P 26 26 26\ntheorem twice : out26 = in26 + in26 by affine')
    for kind in ('elf', 'serialized', 'form'):
        run(sample.replace('out0 = in0', 'out0 = in26'), 'preserved failed', kind)
    run(sample.replace('+ 7 by', '+ 6 by'), 'double failed')
    run(sample.replace('P 2 2 2', 'P 2 2 0'), 'double failed')
    run(sample.replace('P 2 2 2', 'M 2 2 2'), 'affine requires')
    run(sample.replace('in1', 'in27'), 'register 0..26')
    run(sample.replace('7 by', '18446744073709551616 by'), 'unsigned 64-bit')
    run(sample.replace('out2', 'out027'), 'register 0..26')
    run(sample.replace('7 by', '7 + by'), 'unsigned 64-bit')
    run(sample.replace('out2 =', 'out2 =='), 'unsigned 64-bit')
    run(sample.replace('out2 =', 'in2 ='), 'invalid affine syntax')
    run(sample.replace('preserved', 'double'), 'duplicate theorem')
    run(sample + 'F', 'expected Sys program')

    def check(text, error=None, *, imported=0, unverified=False, rows=False):
        source.write_text(text)
        args = [ROOT/'form', '--check']
        if rows:
            args.extend(['--kind', 'rows'])
        args.append(source)
        if unverified:
            args.append('--unverified')
        result = subprocess.run(args, capture_output=True, text=True, timeout=45)
        if error:
            assert result.returncode == 1 and error in result.stderr, result
        else:
            assert result.returncode == 0 and result.stdout.count('checked ') == imported + declarations(text), result

    check((ROOT/'examples/conversion.form').read_text())
    # Occurrence tests must look inside applications, nested bodies and domains.
    for bad in [
        'theorem bad (A : Type) (P : (A -> A) -> Prop) (g : A -> A -> A) (y : A) (h : P (g y)) : P (fun (x : A) => g x x) := h',
        'theorem bad (A : Type) (P : (A -> A) -> Prop) (f : A -> A) (g : A -> A) (h : P f) : P (fun (x : A) => g x) := h',
        'theorem bad (A : Type) (P : (A -> A -> A) -> Prop) (g : A -> A -> A) (h : P g) : P (fun (x y : A) => g y x) := h',
        'theorem bad (A : Type) (P : (A -> A) -> Prop) (g : (A -> A) -> A -> A) (y : A) (h : P (g (fun (z : A) => y))) : P (fun (x : A) => g (fun (z : A) => x) x) := h',
        'theorem bad (A : Type) (P : (A -> A) -> Prop) (B : A -> Type) (y : A) (g : Type -> A -> A) (h : P (g (B y -> A))) : P (fun (x : A) => g (B x -> A) x) := h',
        'theorem bad (A : Type) (P : (A -> A) -> Prop) (f : A -> A) (g : A -> A) (Q : Prop) (q : P f -> Q) (h : P (fun (x : A) => g x)) : Q := q h',
        'theorem bad (P Q : Prop) (h : P) : Q := h',
        # Proof irrelevance must not identify propositions, heads or data.
        'theorem bad (P Q : Prop) (F : Prop -> Prop) (h : F P) : F Q := h',
        'theorem bad (A : Type) (F : A -> Prop) (a b : A) (h : F a) : F b := h',
        'theorem bad (P : Prop) (F G : P -> Prop) (a b : P) (h : F a) : G b := h',
        'theorem bad (A : Type) (P : A -> Prop) (F : forall (x : A), P x -> Prop) (x y : A) (p : P x) (q : P y) (h : F x p) : F y q := h',
        'theorem bad (P Q : Prop) (F : P -> Prop) (p : P) (q : Q) (h : F p) : F q := h',
        'theorem bad (P : Prop) (F : P -> Prop) (p : P) (h : F p) : F h := h',
        'def bad (P : Prop) (B : P -> Type) (a b : P) (u v : B a) (F : B b -> Prop) (h : F u) : F v := h',
        'theorem bad (P : Prop) (F : P -> Prop -> Prop) (x y : P) (Q R : Prop) (h : F x Q) : F y R := h',
        'theorem bad (A : Type) (F : (A -> A) -> Prop) (f : A -> A) (p : A) (h : F (fun (x : A) => f p)) : F (fun (x : A) => f x) := h',
    ]:
        check(bad, 'bad failed type checking')
    print('PASS: dependent eta and proof arguments at application and commit; reject capture, data and head changes')

    equality = (ROOT/'FormLang/Equality.form').read_text()
    check(equality)
    (tmp/'Equality.form').write_text(equality)
    (tmp/'Alias.form').write_text('import Equality\ndef same : forall (A : Type), A -> A :=\n'
                                  '  fun (A : Type) (a : A) => a')
    check('import Equality\nimport Alias\ntheorem reduce : forall (A : Type) (x : A),\n'
          '  Eq A (same A x) x\n  by term refl', imported=declarations(equality)+1)
    (tmp/'Broken.form').write_text('def bogus : Type := Type')
    run('import Broken\nP 1 2 3', 'declaration bogus failed')
    (tmp/'Loop.form').write_text('import test')
    check('import Loop', 'cyclic import')
    (tmp/'Exec.form').write_text('P 0 0 0')
    check('import Exec', 'only explicit term')
    check('import ../Equality', 'expected import NAME')
    (tmp/'Link.form').symlink_to(tmp/'Equality.form')
    check('import Link', 'regular sibling')
    check('def id : Type := Prop\nimport Equality', 'expected import NAME')
    check('def Id : forall (A : Type), A -> A := fun (A : Type) (x : A) => x\n'
          'theorem identity : forall (P : Prop), P -> P by term fun (P : Prop) (h : P) => h\n'
          'theorem beta : forall (P : Prop), P -> P by term fun (P : Prop) => identity (Id Prop P)')
    check('def U : Type30 := Type29')
    check('def bad : Type := bad', 'unknown term name')
    # Syntax errors name their declaration (a beta-redex head is fine; the
    # unbound name inside it is what is reported).
    check('def ok : Type := Prop\ndef here : Type := (fun (x : Type) => nosuch) Prop',
          'declaration here unknown term name')
    check('def ok : Type := Prop\ndef there : Type := (fun x => x) Prop',
          'declaration there invalid term syntax')
    check('def ok : Type := Prop\ndef redex : Type := ((fun (x : Type) (y : Type) => x) Prop) Prop')
    check('def bad : Type := later\ndef later : Type := Prop', 'unknown term name')
    check('def x : Type := Prop\ntheorem x : P -> P by logic intro; exact 1', 'duplicate theorem')
    for bad in (
        'def bad : Type := Type',
        'def bad : Type29 := Type29',
        'def bad : Prop := Prop',
        'def bad : Type := forall (A : Type), A',
        'theorem bad : Type by term Prop',
        'theorem bad : forall (P : Prop), P by term fun (P : Prop) => P',
        'theorem bad : forall (P : Prop) (Q : Prop), P -> Q by term fun (P : Prop) (Q : Prop) (p : P) => p',
        'theorem bad : forall (P : Prop) (p : P), p by term fun (P : Prop) (p : P) => p',
        'def bad : Prop := (fun (A : Type) => Prop) Type',
        'def bad : Prop := Prop Prop',
        'def bad : Prop := fun (A : Prop) (x : A) (y : x) => y',
        'theorem bad : forall (A : Type) (x : A) (y : A), Eq A x y by term '
        'fun (A : Type) (x : A) (y : A) => refl A x',
        # The first x must not be captured by the y binder during substitution.
        'theorem bad : forall (A : Type) (x : A) (y : A), Eq A ((fun (z : A) (u : A) => z) x y) y '
        'by term fun (A : Type) (x : A) (y : A) => refl A y',
        'def bad : forall (A : Type) (B : A -> Type) (f : forall (a : A), B a) (x : A) (y : A), B y '
        ':= fun (A : Type) (B : A -> Type) (f : forall (a : A), B a) (x : A) (y : A) => f x',
    ):
        check(equality + '\n' + bad, 'declaration bad failed type checking')
    rules = """def State : Type := Prop
structure Lease (P : Prop) (Q : Prop) : Prop where
  access : P; paid : Q
inductive Reach : State -> Prop where
  | pure (P : State) (x : P) : Reach P
  | bind (P : State) (x : Reach P) : Reach P
theorem again (P Q : Prop) (h : Lease P Q) : Reach Q :=
  have r : Reach Q := Reach_pure Q (Lease_paid P Q h); Reach_bind Q r
"""
    # Fold Reach with the identity motive, using the induction hypothesis at bind.
    proof = """import Rules
theorem sound (P : State) (r : Reach P) : P :=
  let step : forall (X : State), X -> X := fun (X : State) (x : X) => x;
  r (fun (X : State) => X) step step
theorem paid (P Q : Prop) (h : Lease P Q) : Q := sound Q (again P Q h)
def first : forall (A : Type) (x y : A), A := fun (A : Type) (x y : A) => x
"""
    (tmp/'Rules.form').write_text(rules)
    check(proof, imported=9)  # State, four Lease declarations, three Reach declarations, again
    check(proof.replace('step step', 'step'), 'sound failed type checking')
    check(proof.replace('step step', 'step step; step'), 'invalid term syntax')
    check('import Rules junk', 'expected import NAME')
    for old, new, error in (
        ('Lease_paid', 'Lease_access', 'again failed type checking'),
        ('; Reach_bind Q r', '; Reach_bind Q r; r', 'invalid term syntax'),
        ('(x : Reach P)', '(x : Reach P -> P)', 'invalid or excessive indexed proposition'),
        (': Reach P\ntheorem', ': Reach P |\ntheorem', 'invalid or excessive indexed proposition'),
        ('paid : Q', 'paid : Q;', 'invalid or excessive structure'),
        ('paid : Q', '; '.join(f'f{i} : Q' for i in range(16)), 'invalid or excessive structure'),
    ):
        assert rules.count(old) == 1
        (tmp/'Rules.form').write_text(rules.replace(old, new))
        check(proof, error)

    # Substitution under a grouped binder must retain the outer x.
    check('import Equality\ntheorem bad (A : Type) (x y : A) : Eq A ((fun (u v : A) => u) x y) y := '
          'let f : A -> A -> A := fun (u v : A) => u; refl A (f x y)',
          'bad failed type checking')
    count = 'def Count : Type2 := forall (X : Type1), (X -> X) -> X -> X\ndef n : Count := '
    twice = ('\ndef iter (A : Type) (f : (A -> A) -> (A -> A)) : '
             'n Type (fun (B : Type) => B -> B) A := f')
    check(count + '2' + twice)
    check(count + '1' + twice, 'iter failed type checking')
    check(count + '65536', 'invalid term syntax')
    check(count + '2x', 'invalid term syntax')
    # Compare with ordinary unary iteration, not a second decimal literal.
    for value in (63, 64, 65, 79, 80, 256, 513):
        explicit = 'fun (X : Type1) (f : X -> X) (z : X) => ' + 'f (' * value + 'z' + ')' * value
        subject = (count + str(value) + '\ndef iterated : Count := ' + explicit + '\n'
                   'theorem exact (P : Count -> Prop) (h : P iterated) : P n := h\n')
        check(subject)
        check(subject.replace('f (z)', 'z'), 'exact failed type checking')
    # Inference has 4096 binder slots. Replaying a let under the full
    # remaining 4093 must still need only the three binders X, f and z.
    implicit = (count.splitlines()[0] + '\n'
                'def ident : forall {T : Type3}, T -> T := fun (T : Type3) (t : T) => t\n')
    group = '(' + 'x ' * 4093 + ': Count)'
    for alias, tail in (('', '64'), ('let k := 64; ', 'k')):
        check(implicit + f'def deep : forall {group}, ident Count := {alias}fun {group} => {tail}\n')
    check(implicit + 'def marked : (fun (T : Type{succ(u)}) => Count) Type{u} := 64\n'
          f'def deep : forall {group}, ident Count := fun {group} => marked.{{0}}\n')
    alias = ('theorem alias (A : Type) (x z : A) (P : A -> Prop) (h : P x) : P x := '
             'let y : A := x; have hy : P y := h; hy')
    check(alias)
    check(alias.replace('let y', 'have y'), 'alias failed type checking')
    check(alias.replace('y : A := x', 'y : A := z'), 'alias failed type checking')
    check(alias.replace('have hy', 'let ignored : A := P; have hy'), 'alias failed type checking')
    check(alias.replace('have hy : P y := h; hy',
                        '(fun (x w : A) => let v : P y := h; v) z z'))
    check(alias.replace('have hy : P y := h; hy',
                        '(fun (x w : A) => let v : P y := h; v) z z').replace('P x := let', 'P z := let'),
          'alias failed type checking')
    data = """inductive Box (A : Type) : Type1 where | empty : Box A | put (item : A) (rest : Box A) : Box A
inductive Bit : Type1 where | zero : Bit | one : Bit
theorem putLaw (A : Type) (x z : A) (f : A -> A -> A) (P : A -> Prop) (h : P (f x z)) :
  P (Box_fold A (Box_put A x (Box_empty A)) A z f) by term h
theorem bitLaw (A : Type) (x z : A) (P : A -> Prop) (h : P z) : P (Bit_fold Bit_one A x z) by term h
"""
    check(data, imported=14)  # families, constructors, folds, validity and closure proofs
    check(data.replace('Bit_one', 'Bit_zero'), 'bitLaw failed type checking')
    check(data.replace('f x z', 'f z x'), 'putLaw failed type checking')
    check(data.replace('rest : Box A', 'rest : Box A -> A'), 'type constructor declaration')
    (tmp/'Rules.form').write_text(rules)
    check(proof + data, imported=9 + 14)
    tree = """inductive Tree (A : Type) : Type1 where | leaf (x : A) : Tree A | pair (l : Tree A) (r : Tree A) : Tree A
theorem build (A : Type) (l r : Tree A) (hl : Tree_valid A l) (hr : Tree_valid A r) : Tree_valid A (Tree_pair A l r) by term Tree_valid_pair A l r hl hr
theorem invariant (A : Type) (v : Tree A) (h : Tree_valid A v) (B : Type) (g : A -> B) (f : B -> B -> B) (Q : B -> Prop) (base : forall (x : A), Q (g x)) (step : forall (x y : B), Q x -> Q y -> Q (f x y)) : Q (Tree_fold A v B g f) by term h (fun (t : Tree A) => Q (Tree_fold A t B g f)) base (fun (l r : Tree A) => step (Tree_fold A l B g f) (Tree_fold A r B g f))
"""
    check(tree, imported=7)
    grouped = tree.replace('(l : Tree A) (r : Tree A)', '(l r : Tree A)')
    check(grouped, imported=7)
    check(grouped.replace('| pair (l r', '| pair (l l'), 'type constructor declaration')
    check(tree.replace('l r hl hr', 'l r hr hl'), 'build failed type checking')
    check(tree.replace('t B g f)) base', 't B g f)) step'), 'invariant failed type checking')
    grow = """def State : Type := Prop
def Growable (P : State) : State := P -> P
inductive Grow : State -> Prop where
  | start (P : State) (p : P) : Grow P
  | more (P : State) (h : Grow P) : Grow (Growable P)
theorem next (P : Prop) (p : P) : Grow (Growable P) := Grow_more P (Grow_start P p)
"""
    check(grow, imported=3)
    paired = grow.replace('(h : Grow P)', '(h k : Grow P)').replace(
        'P (Grow_start P p)', 'P (Grow_start P p) (Grow_start P p)')
    check(paired, imported=3)
    check(paired.replace('h k : Grow P', 'h k : Grow h'), 'indexed proposition')
    check(grow.replace('Growable P', 'Growable (Grow P)'), 'indexed proposition')

    rewrite = (equality + '\ntheorem sameX (A : Type) (x : A) : Eq A x x := by rfl\n'
               'theorem via (A : Type) (x y z : A) (h : Eq A x y) (k : Eq A y z) : '
               'Eq A x z := by rw [h, k]')
    check(rewrite)
    backwards = rewrite.replace('via (A : Type) (x y z : A) (h : Eq A x y)',
                                'via (A : Type) (x y z : A) (h : Eq A y x)').replace('[h, k]', '[<-h, k]')
    check(backwards)
    check(backwards.replace('<-h', '<- h'))
    check(backwards.replace('<-h', 'h'), 'via failed type checking')
    check(backwards.replace('<-h', '<-k'), 'via failed type checking')
    check(backwards.replace('<-h', '<- missing'), 'equality proof script')
    check(rewrite.replace('[h, k]', '[k, h]'), 'via failed type checking')
    check(rewrite.replace('[h, k]', '[h, x]'), 'via failed type checking')
    check(rewrite.replace('via (A', 'via (ZZp : Prop) (A'), 'equality proof script')
    check(rewrite + '; exact h', 'equality proof script')
    for relation, carrier, left, right in (('EqN', 'Count', 'a', 'b'), ('At', 'Offset', 'b', 'a')):
        law = (count.split('\n')[0].replace('Count', carrier) + '\n'
               f'def {relation} (a b : {carrier}) : Prop := '
               f'forall (P : {carrier} -> Prop), P {left} -> P {right}\n'
               f'theorem fixed : {relation} 2 2 := by rfl')
        check(law)
        check(law.replace('2 2', '2 3'), 'fixed failed type checking')
        if relation == 'At':
            check(law.replace('rfl', 'rw [fixed]'), 'equality proof script')
        else:
            check(law.replace('rfl', 'rw [fixed]'), 'unknown term name')
            via = law + ('\ntheorem via (a b c : Count) (h : EqN b a) (k : EqN b c) : '
                         'EqN a c := by rw [<- h, k]')
            check(via)
            check(via.replace('<- h', 'h'), 'via failed type checking')
    print('PASS: constructor folds, indexed compatibility and checked equality scripts')
    print('PASS: imported indexed folds, records, grouped binders, local proofs and Count')

    named = 'registers x y result\nresult = x + y\n'
    combined = named + 'theorem add : out2 = in0 + in1 by affine\n' + equality
    assert run(combined) == run('P 2 0 1')
    # A self-copy preserves the declared register, not its scratch slot.
    # The exact same macro applies when a later assignment overwrites it.
    alias = ('registers x y\nx = x\n'
             'theorem kept : out0 = in0 by affine\n'
             'theorem cleared : out2 = 0 by affine\n')
    run(alias.replace('out2 = 0', 'out2 = in2'), 'cleared failed')
    for kind in ('elf', 'rows', 'serialized'):
        assert run(alias, kind=kind) == run('A 2 0 2 0 0 1 0 0 2', kind=kind)
        assert run('registers x y\nx=x\nx=3+4\n', kind=kind) == run(
            'A 5 0 2 0 0 1 0 0 2 0 2 3 0 0 3 4 0 1 0 2 3', kind=kind)
    for kind in ('elf', 'form', 'serialized'):
        run(combined + '\ndef bad : Type := Type', 'declaration bad failed', kind)
    for invalid in ('registers x x\nx = 1', 'registers x\ngoto absent',
                    'registers x\nx = [x + 1', 'registers x\nx = unknown'):
        run(invalid, 'native assembler rejected')
    print('PASS: native dependent proofs, universes, capture avoidance and proof erasure')

    # Commuting the sum preserves the affine theorem, but not the words.
    exact = (ROOT/'examples/image.form').read_text()
    commuted = exact.replace('result = x + y', 'result = y + x')
    check(exact, rows=True)
    check(commuted, 'exact_row failed type checking', rows=True)
    check(commuted.split('def ImageFold')[0] + 'theorem sum : out2 = in0 + in1 by affine', rows=True)
    assert run(exact, kind='rows') == struct.pack('<4Q', 1, 2, 0, 1)
    for kind in ('rows', 'elf', 'serialized'):
        assert run(exact, kind=kind) == run(exact.split('def ImageFold')[0], kind=kind)
        run(commuted, 'exact_row failed type checking', kind)
        run(exact.replace('result = x + y', 'result = x + y\nresult = x + y'),
            'exact_row failed type checking', kind)
    body = exact[exact.index('def ImageFold'):exact.index('# Opcode')]
    image = body + 'def emitted : ImageFold := @image\n'
    check(image, 'invalid term syntax')
    check('A 0\n' + image, 'invalid term syntax')
    for spelling in ('@', '@im', '@Image', '@imageX', '@image0', '@image_', 'f@image'):
        check('F\n' + image.replace('@image', spelling),
              'unknown term name' if spelling == 'f@image' else 'invalid term syntax')
    check('F\n' + body + 'def ill : ImageFold := (fun (x : Type) => x) @image',
          'ill failed type checking')
    (tmp/'Remote.form').write_text(image)
    check('import Remote\nF', 'only explicit term')
    (tmp/'Remote.form').write_text(body + '# @image is inert here\n')
    check('import Remote\nF\ndef keep : ImageFold := (fun (image : ImageFold) => @image) @image',
          imported=1, unverified=True, rows=True)
    full = 2**64 - 1
    assert run(f'L 0 {full}\n' + image, kind='rows') == struct.pack('<4Q', 0, 0, full, 0)
    print('PASS: reflected ISA words, stale/absent images, imported scope and erasure')

    folds = (ROOT/'FormLang/ByteFold.form').read_text()
    byte_fold = folds[folds.index('def ByteFold'):folds.index('def foldBytes')]
    tiny = 'L 0 7\n'
    for atom in ('@source', '@payload'):
        quote = byte_fold + f'def quoted : ByteFold := {atom}\n'
        check(tiny + quote, unverified=True, rows=True)
        check(quote, 'invalid term syntax')
        check('A 0\n' + quote, 'invalid term syntax')
        check(tiny + quote.replace(atom, atom + 'X'), 'invalid term syntax')
        (tmp/'Remote.form').write_text(quote)
        check('import Remote\n' + tiny, 'only explicit term')
        for kind in ('rows', 'elf', 'serialized'):
            assert run(tiny + quote, kind=kind) == run(tiny, kind=kind)
    print('PASS: root-only source and payload quotes and erasure')

    def native(text, *args, error=None):
        path = source.with_suffix('.lean') if args[0] == '--port' else source
        output = tmp/('out.form' if args[0] == '--port' else 'out')
        path.write_text(text)
        output.write_bytes(b'prior')
        command = [ROOT/'form', *args, path, output]
        if args[0] == '--assembly' or (
                args[0] == '--proof-frame' and 'system' in text.splitlines()):
            command.append('--unverified')
        result = subprocess.run(command, capture_output=True, text=True, timeout=45)
        data = output.read_bytes()
        if error:
            assert result.returncode == 1 and error in result.stderr, (text, result)
            assert data == b'prior', result
        else:
            assert result.returncode == 0 and data not in (b'', b'prior'), result
            return data

    data_cases(check, native)
    sharing_cases(native)
    for suite in ('test-form-inference.py', 'test-form-tactics.py'):
        subprocess.run([sys.executable, ROOT/'scripts'/suite], check=True)

    lean = 'theorem keep (P : Prop) (h : P) : P := by exact h\n'
    translated = native(lean, '--port').decode()
    assert translated.strip() == 'theorem keep ( P : Prop ) ( h : P ) : P := h', translated
    check(translated)
    # The wire contains no inferred types or verdicts, just the ordered
    # action count and pairs. A failed proof may not publish even a prefix.
    shared = """def dup (A : Type) (f : A -> A -> A) (x : A) : A :=
  let y := f x x; let y := f y x; f y y
def scoped (A : Type) (x : A) : A -> A :=
  let T := A; let y := x; fun (x : T) => y
def shadow (A : Type) : A -> A := let y := A; fun (y : y) => y
def typed (A : Type) (x : A) : A := let y := x; let y : A := y; y
def result (A : Type) (x : A) : (let R := A; R) := x
theorem under (P : Prop) : forall (Q : Prop), (let R := Q -> P; R -> R) :=
  fun (Q : Prop) (f : Q -> P) => f
"""
    inline = """def dup (A : Type) (f : A -> A -> A) (x : A) : A :=
  f (f (f x x) x) (f (f x x) x)
def scoped (A : Type) (x : A) : A -> A := fun (z : A) => x
def shadow (A : Type) : A -> A := fun (y : A) => y
def typed (A : Type) (x : A) : A := let y : A := x; y
def result (A : Type) (x : A) : A := x
theorem under (P : Prop) : forall (Q : Prop), (Q -> P) -> Q -> P :=
  fun (Q : Prop) (f : Q -> P) => f
"""
    assert native(inline, '--proof-frame') == native(shared, '--proof-frame')
    bad = translated + '\ndef bad (A : Type) (x : A) (f : A -> A -> A) : A := '
    # Each doubling is well typed, but the expanded tree exceeds the term budget.
    huge = 'let y := x; ' + 'let y := f y y; ' * 32 + 'y'
    native(bad + 'let y := y; y', '--proof-frame', error='unknown term name')
    for body in ('let y := x; x',
                 'let y := x; (fun (y : A) => y) x', huge):
        native(bad + body, '--proof-frame', error='invalid term syntax')
    native(bad + 'let y := A; y', '--proof-frame', error='bad failed type checking')
    # Capturing x would incorrectly make this return a B.
    native('def capture (A B : Type) (x : A) : B -> B := let y := x; fun (x : B) => y',
           '--proof-frame', error='capture failed type checking')
    frame = native(translated, '--proof-frame')
    n, = struct.unpack_from('<Q', frame)
    assert n and len(frame) == 8 + 16*n and struct.unpack_from('<QQ', frame, -16) == (8, 0)
    (tmp/'replay.bin').write_bytes(frame)
    assert native(translated, '--proof-frame', '--reference', tmp/'replay.bin') == frame
    native(equality, '--proof-frame', '--reference', tmp/'replay.bin', error='differs from bootstrap reference')
    native(translated + '\ntheorem bad (P Q : Prop) (x : P) : Q := x', '--proof-frame',
           error='bad failed type checking')
    native(translated + '\ntheorem logicOk : A -> A by logic intro; exact 1',
           '--proof-frame', error='term-only proof closure')
    levels = """universe u v w
def uid (A : Sort u) (x : A) : A := x
def comp (A : Sort u) (B : Sort v) (C : Sort w) (f : B → C) (g : A → B) (x : A) : C := f (g x)
def big (A : Type (max u (v+1))) : Type (max u (v+1)) := A
def prod (A : Sort u) (B : Sort v) : Sort (imax u v) := A → B
def num : Sort 2 := Type 0
"""
    published = native(levels, '--port').decode()
    assert published.strip() == """def uid ( A : Sort{u} ) ( x : A ) : A := x
def comp ( A : Sort{u} ) ( B : Sort{v} ) ( C : Sort{w} ) ( f : B -> C ) ( g : A -> B ) ( x : A ) : C := f ( g x )
def big ( A : Type{max(u,succ(v))} ) : Type{max(u,succ(v))} := A
def prod ( A : Sort{u} ) ( B : Sort{v} ) : Sort{imax(u,v)} := A -> B
def num : Sort{2} := Type{0}""", published
    check(published)
    for level in ('(max u)', '(v+)', 'z'):
        native(levels + f'def bad (A : Sort u) : Sort {level} := A\n', '--port',
               error='explicit Lean declarations')
    native(levels + 'def bad (A : Sort u) : Sort v := A\n', '--port',
           error='bad failed type checking')

    port_sample = """universe u v
def uid (A : Sort u) (x : A) : A := x
def use (P : Prop) (h : P) : P := uid.{0} P h
def self (A : Type) (x : A) : A := uid.{1} A x
def nested (A : Sort (max u (v + 1))) (x : A) : A := uid.{(max u (v + 1))} A x
"""
    port_pair = """universe u v
def fst (A : Sort u) (B : Sort v) (x : A) : A := x
def checkPair (A : Sort u) (B : Type v) (x : A) : A := fst.{u, (v + 1)} A B x
"""
    for text, expected in ((port_sample, ['uid.{0}', 'uid.{1}', 'uid.{max(u,succ(v))}']),
                           (port_pair, ['fst.{u,succ(v)}'])):
        result = native(text, '--port').decode()
        assert [token for token in result.split() if '.{' in token] == expected, result
        check(result)
    for bad in ('uid.{0,}', 'uid.{w}', 'uid.{0'):
        native(port_sample.replace('uid.{0}', bad), '--port', error='explicit Lean declarations')
    native(port_sample.replace('uid.{0}', 'uid.{1}'), '--port', error='use failed type checking')
    native(port_pair.replace('u, (v + 1)', 'u'), '--port', error='invalid term syntax')

    uid = 'def uid (A : Sort{u}) (x : A) : A := x\n'
    library = uid + """def fst (A : Sort{u}) (B : Sort{v}) (x : A) : A := x
def mono (P : Prop) : Prop := P
theorem keepAt (A : Sort{z}) (x : A) (P : A -> Prop) (h : P x) : mono (P x) := h
def reverse (A : Sort{z}) (B : Sort{v}) (x : A) : A := fst.{z,v} A B x
def indirect (P : Prop) : Prop := (fun (F : Sort{w} -> Sort{w}) => P) (fun (X : Sort{w}) => X)
def relay (P : Prop) : Prop := indirect P
"""
    calls = """def swap (A : Sort{v}) (B : Sort{u}) (x : A) : A := fst.{v,u} A B x
def ordered (A : Type) (B : Prop) (x : A) : A := reverse.{0,1} A B x
theorem useKeep (A : Type) (x : A) (P : A -> Prop) (h : P x) : relay.{1} (P (uid.{1} A x)) := keepAt.{1} A x P h
def local (P : Prop) (uid : P) : P := uid
"""
    (tmp/'Specialize.form').write_text(library)
    check('import Specialize\n' + calls, imported=declarations(library))
    assert native('import Specialize\n' + calls, '--proof-frame') == native(library + calls, '--proof-frame')
    for bad in ('uid.{}', 'uid.{1,0}', 'uid.{1,}', 'uid.{1', 'uid.{1}}', 'uid .{1}',
                'uid.{max(u,v}', 'fst.{1}', 'mono.{1}', 'relay.{1,0}'):
        native(library + f'def bad (A : Type) (x : A) : A := {bad} A x\n',
               '--proof-frame', error='invalid term syntax')
    check(uid + 'def bad (uid : Prop) : Prop := uid.{1} Prop uid', 'invalid term syntax')
    wrong = uid + 'def bad (A : Type) (x : A) : A := uid.{0} A x\n'
    native(wrong, '--proof-frame', error='bad failed type checking')
    run('P 1 2 3\n' + wrong, 'bad failed type checking')

    # Each specialization doubles the occurrences of u in the original sort.
    chain = 'def D0 (A : Sort{u}) : Sort{u} := A\n'
    for i in range(7):
        chain += f'def D{i+1} (A : Sort{{u}}) : Sort{{u}} := D{i}.{{max(u,u)}} A\n'
    check(chain)
    native(chain + 'def D8 (A : Sort{u}) : Sort{u} := D7.{max(u,u)} A\n',
           '--proof-frame', error='D8 failed type checking')

    universal = '''def U (A : Sort{u}) (x : A) : A := x
def Higher (A : Type{u}) : Sort{succ(u)} := A
def Product (A : Sort{u}) (B : Sort{v}) : Sort{imax(u,v)} := A -> B
def Big (A : Type{u}) (B : Type{v}) : Type{max(u,v)} := A -> B
def Both (A : Sort{max(max(u,v),w)}) : Sort{max(w,max(v,u))} := A
def assoc (A : Sort{imax(u,imax(v,w))}) : Sort{imax(max(u,v),w)} := A
def Whole : Sort{succ(z)} := Sort{z}
def Small (A : Sort{0}) : Prop := A
def Bound (A : Sort{31}) : Sort{31} := A
'''
    use = 'theorem T (A : Sort{u}) (x : A) (P : A -> Prop) (h : P x) : P (U A x) := h\n'
    (tmp/'Universal.form').write_text(universal)
    imported = 'import Universal\n' + use
    check(imported, imported=declarations(universal))
    symbolic = native(universal + use, '--proof-frame')
    reference = tmp/'universal.bin'
    reference.write_bytes(symbolic)
    assert native(imported, '--proof-frame', '--reference', reference) == symbolic
    actions = list(struct.iter_unpack('<QQ', symbolic[8:]))
    assert len(actions) == struct.unpack_from('<Q', symbolic)[0]
    for level in ([1055], [1056, 1060], [1059], [1056, 1057, 1062],
                  [1056, 1057, 1061, 1060], [1056, 1057, 1061, 1058, 1061]):
        expected = [(0, n) for n in (*level, 1063)]
        assert any(actions[i:i+len(expected)] == expected for i in range(len(actions)))
    for bad in (
        'def bad (A : Sort{imax(u,imax(v,w))}) : Sort{imax(max(u,v),v)} := A',
        'def bad (A : Sort{u}) (B : Sort{v}) : Sort{max(u,v)} := A -> B',
        'def bad (A : Sort{u}) : Type{u} := A',
        'def bad (A : Sort{u}) : Sort{v} := A',
        'theorem bad (A : Sort{u}) (F : A -> Prop) (a b : A) (h : F a) : F b := h',
    ):
        native(universal + bad, '--proof-frame', error='bad failed type checking')
    for level in ('', '32', '01', 'x', 'u ', 'succ()', 'max(u)', 'imax(u, v)', 'max(u,v,w)',
                  'succ(' * 65 + 'u' + ')' * 65):
        native(universal + f'def bad (A : Sort{{{level}}}) : Sort{{u}} := A',
               '--proof-frame', error='invalid term syntax')
    assert run('F\n' + universal + use) == run('F\n' + translated)
    run('F\n' + universal + 'def bad : Type{u} := Type{u}', 'bad failed type checking')
    print('PASS: universal levels, imported replay, proof erasure and rejection controls')

    equations = """theorem reflSelf (A : Type) (x : A) : x = x := by rfl
theorem fwd (A : Type) (x y z : A) (h : x = y) (k : y = z) : x = z := by rw [h,k]
"""
    eq_body = native(equations, '--port').decode()
    assert eq_body.count('def Eq ') == 1 and 'fwd' in eq_body
    check(eq_body)
    reverse = ('section Paths\nvariable (A : Type) (x y z : A)\n'
               'theorem back (h : y = x) (k : y = z) : x = z := by rw [←h,k]\n'
               'end Paths\n' + lean)
    check(native(reverse, '--port').decode())
    native(reverse.replace('←h', 'h'), '--port', error='explicit Lean declarations')
    single = ('section Paths\nvariable (A : Type) (x y : A)\n'
              'theorem back (h : y = x) : x = y := by rw [←h]\nend Paths\n')
    check(native(single, '--port').decode())
    native(single.replace('←h', 'h'), '--port', error='explicit Lean declarations')

    kernel = ROOT/'scripts/kernel'
    record = """structure Pair (P Q : Prop) : Prop where left right : P; last : Q
theorem take (P Q : Prop) (p : P) (q : Q) : Q := Pair_last P Q (Pair_mk P Q p p q)
"""
    explicit = record.replace('(P Q : Prop)', '(P : Prop) (Q : Prop)', 1).replace(
        'left right : P', 'left : P; right : P')
    assert native(record, '--proof-frame') == native(explicit, '--proof-frame')
    check(record, imported=5)
    check(record.replace('p p q', 'p q p'), 'take failed type checking')
    for old, new in (
        ('P Q : Prop', 'P P : Prop'), ('left right', 'left left'),
        ('left right', 'left Q'), ('left right : P', 'left right : left'),
        ('P Q : Prop', 'P Q : P'),
        ('P Q', 'P Q ' + ' '.join(f'p{i}' for i in range(15))),
        ('left right', ' '.join(f'f{i}' for i in range(16))),
    ):
        native(record.replace(old, new, 1), '--proof-frame', error='invalid or excessive structure')

    indexed = count.splitlines()[0] + """
structure Bounds (P : Count -> Prop) (lo : P 0) : Prop where first : P 0; last : P 12
theorem low (P : Count -> Prop) (a : P 0) (b : P 12) : P 0 := Bounds_first P a (Bounds_mk P a a b)
theorem high (P : Count -> Prop) (a : P 0) (b : P 12) : P 12 := Bounds_last P a (Bounds_mk P a a b)
"""
    check(indexed, imported=4)
    check(indexed.replace('Bounds_last', 'Bounds_first'), 'high failed type checking')
    for site in ('lo : P 0', 'last : P 12'):
        for bad in ('0x', '65536', '18446744073709551616'):
            native(indexed.replace(site, site.split(' P ')[0] + ' P ' + bad), '--proof-frame',
                   error='invalid or excessive structure')

    steps = count.splitlines()[0] + """
inductive Steps : Count -> Prop where
  | start : Steps 0
  | next (h : Steps 0) : Steps 1
theorem one : Steps 1 := Steps_next Steps_start
"""
    check(steps, imported=3)
    check(steps.replace('Steps_next Steps_start', 'Steps_start'), 'one failed type checking')
    for site in ('start : Steps 0', 'h : Steps 0'):
        for bad in ('0x', '65536', '18446744073709551616'):
            native(steps.replace(site, site[:-1] + bad), '--proof-frame',
                   error='invalid or excessive indexed proposition')
    charges = (kernel/'Charges.form').read_text()
    charge_frame = native(charges, '--proof-frame')
    leader = '.mk (TickSum_left'
    assert leader in charges and '| leader a b g c r ih' in charges
    assert native(charges.replace(leader, 'Accurate_mk (tick a) b (tick g) c r (TickSum_left', 1),
                  '--proof-frame') == charge_frame
    # Recursive premise indices are not the constructor result indices.
    native(charges.replace(leader, 'Accurate_mk a b g c r (TickSum_left', 1),
           '--proof-frame', error='everyPrefix failed type checking')
    native(charges.replace('| leader a b g c r ih', '| leader b a g c r ih', 1),
           '--proof-frame', error='invalid or excessive structured proof')
    native(charges.replace('start : Charges 0', 'start : Charges 1', 1), '--proof-frame',
           error='everyPrefix failed type checking')

    inferred = """def uid {A : Sort{u}} (x : A) : A := x
def use (A : Type) (x : A) : A := uid.{1} x
def pair {A B : Type} (x : A) (y : B) : A := x
def pick (A B : Type) (x : A) (y : B) : A := pair x y
theorem keep (P : Prop) (h : P) : P := h
theorem again (Q : Prop) (e : Q) : Q := keep _ e
theorem both {A : Type} {x y : A} (a : A) (R : A -> A -> Prop) (e : R x y) : R x y := e
theorem indices (A : Type) (x y : A) (R : A -> A -> Prop) (e : R x y) : R x y := both x R e
theorem shifted (Q : Prop) (e : forall (P : Prop), P -> Q) (k : forall (R : Prop), R -> R) : forall (P : Prop), P -> Q := k _ e
theorem shadow (A : Type) (F : A -> Prop) (x : A) (e : F x) (x : A) (P : Prop) (f : forall (z : A), F z -> P) : P := f _ e
"""
    explicit = inferred.replace('uid.{1} x', '@uid.{1} A x').replace('pair x y', '@pair A B x y')
    explicit = explicit.replace('both x R e', '@both A x y x R e')
    explicit = explicit.replace('keep _ e', 'keep Q e').replace('k _ e', 'k (forall (P : Prop), P -> Q) e')
    explicit = explicit.replace('(e : F x) (x : A)', '(e : F x) (unused : A)').replace('f _ e', 'f x e')
    assert native(inferred, '--proof-frame') == native(explicit, '--proof-frame')
    native(inferred + 'def bad (A : Type) {x : A} : A := x', '--proof-frame', error='invalid term syntax')
    native(inferred + 'theorem bad (P : Prop) : P -> P := keep _ _', '--proof-frame',
           error='cannot infer implicit argument')
    for bad in ('{}', '{A : Type)'):
        native(inferred + f'def bad {bad} (x : A) : A := x', '--proof-frame', error='expected Sys program')
    native(inferred + 'def bad (A B : Type) (x : A) (y : B) : A := @pair _ A x y',
           '--proof-frame', error='bad failed type checking')

    rel = """def Rel {A : Type} (x y : A) : Prop := forall (P : A -> Prop), P x -> P y
theorem invert {A : Type} {x y : A} (h : Rel x y) : Rel y x := h (fun (z : A) => Rel z x) (fun (P : A -> Prop) (hx : P x) => hx)
theorem twice (A : Type) (x y : A) (h : Rel x y) (P : Prop) : Rel x y := have k : Rel y x := invert h; invert k
"""
    expanded = rel.replace('{A : Type}', '(A : Type)').replace('{x y : A}', '(x y : A)')
    for var in 'xyz':
        expanded = expanded.replace('Rel ' + var, 'Rel A ' + var)
    expanded = expanded.replace('invert h', 'invert A x y h').replace('invert k', 'invert A y x k')
    assert native(rel, '--proof-frame') == native(expanded, '--proof-frame')
    double = rel + 'theorem chain (A : Type) (x y : A) (h : Rel x y) : Rel x y := invert (invert h)'
    assert native(double, '--proof-frame') == native(double.replace(
        'invert (invert h)', '@invert A y x (@invert A x y h)'), '--proof-frame')
    nested = """theorem nested (P : Prop) (e : P) : P := keep _ (keep P e)
def twiceUid (A : Type) (x : A) : A := uid.{1} (uid.{1} x)
def dep (A : Type) (P : A -> Type) (f : forall (a : A), P a) (x y : A) : P x := uid.{1} (f x)
"""
    spelled = nested.replace('keep _', 'keep P').replace(
        'uid.{1} (uid.{1} x)', '@uid.{1} A (@uid.{1} A x)').replace(
        'uid.{1} (f x)', '@uid.{1} (P x) (f x)')
    assert native(inferred + nested, '--proof-frame') == native(inferred + spelled, '--proof-frame')
    native(inferred + nested.replace('P x :=', 'P y :='), '--proof-frame', error='dep failed type checking')

    wrap = 'def wrap {A B : Type} (f : A -> B) (x : A) : B := f x\n'
    first = 'def first {A : Type} (f : forall (B : Type), B -> A) (x : A) : A := f A x\n'
    functions = wrap + first + """def use (X Y : Type) (f : X -> Y) (x : X) : Y := wrap f x
def call (X : Type) (f : X -> X -> X) (x : X) : X -> X := wrap f x
def firstUse (C : Type) (f : forall (T : Type), T -> C) (x : C) : C := first f x
"""
    expanded = functions.replace('wrap f x', '@wrap X Y f x', 1).replace('wrap f x', '@wrap X (X -> X) f x')
    expanded = expanded.replace('first f x', '@first C f x')
    assert native(functions, '--proof-frame') == native(expanded, '--proof-frame')
    # Neither T nor a may escape the Pi binder inside the type of f.
    for escape in (first + 'def escape (C : Type) (f : forall (T : Type), T -> T) (x : C) : C := first f x',
                   wrap + 'def escape (A : Type) (f : forall (a : A), forall (P : A -> Type), P a) (x : A) : A := wrap f x'):
        native(escape, '--proof-frame', error='invalid term syntax')
    native(first + 'def escape (C : Type) (g : C -> forall (T : Type), T -> T) (x : C) : C := first (g x) x',
           '--proof-frame', error='invalid term syntax')

    implicit_uid = 'def uid {A : Sort{u}} (x : A) : A := x\n'
    (tmp/'Implicit.form').write_text(implicit_uid)
    over = 'def over (A : Type) (x : A) : A := @uid.{1} A x\n'
    assert native('import Implicit\n' + over, '--proof-frame') == native(
        implicit_uid + over.replace('@uid.{1} A x', 'uid.{1} x'), '--proof-frame')

    port = """universe u
def uid {A : Sort u} (x : A) : A := x
def use (A : Type) (x : A) : A := uid.{1} x
def over (A : Type) (x : A) : A := @uid.{1} A x
theorem keep (P : Prop) (h : P) : P := h
theorem again (Q : Prop) (e : Q) : Q := keep _ e
def fst {A B : Type} (x : A) (y : B) : A := x
def both (A B : Type) (x : A) (y : B) : A := fst x y
"""
    implicit_translation = native(port, '--port').decode()
    assert implicit_translation.strip() == """def uid { A : Sort{u} } ( x : A ) : A := x
def use ( A : Type ) ( x : A ) : A := uid.{1} x
def over ( A : Type ) ( x : A ) : A := @uid.{1} A x
theorem keep ( P : Prop ) ( h : P ) : P := h
theorem again ( Q : Prop ) ( e : Q ) : Q := keep _ e
def fst { A B : Type } ( x : A ) ( y : B ) : A := x
def both ( A B : Type ) ( x : A ) ( y : B ) : A := fst x y""", implicit_translation
    native(port.replace('@uid.{1}', '@uid.{0}'), '--port', error='over failed type checking')
    native(port.replace('keep _ e', 'keep _'), '--port', error='cannot infer implicit argument')
    native(port.replace('{A : Sort u}', '{A : Sort u)'), '--port', error='explicit Lean declarations')

    logic = (kernel/'Logic.form').read_text() + '\n'
    formula = 'def formula (P Q R : Prop) : Prop := '
    infix = r'~P /\ Q /\ R \/ P -> Q <-> R <-> P'
    prefix = 'Iff (Or (And (Not P) (And Q R)) P -> Q) (Iff R P)'
    assert native(logic + formula + infix, '--proof-frame') == native(
        logic + formula + prefix, '--proof-frame')
    native(logic + formula + 'P /\\', '--proof-frame', error='invalid term syntax')
    native(logic + formula.replace('P Q R', 'And P Q R') + infix,
           '--proof-frame', error='invalid term syntax')
    connectives = """theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := @And.intro Q P (@And.right P Q h) (@And.left P Q h)
theorem nested (P Q R : Prop) (h : P ∧ Q ∧ R) : Q := @And.left Q R (@And.right P (Q ∧ R) h)
theorem inject (P Q : Prop) (p : P) : P ∨ Q := @Or.inl P Q p
theorem neg (P : Prop) (h : ¬P) : P → False := h
def formula (P Q R : Prop) : Prop := ¬P ∧ Q ∨ P → Q ↔ R
theorem yes : True := @True.intro
theorem no (P : Prop) (h : False) : P := @False.elim P h
theorem other (P Q : Prop) (q : Q) : P ∨ Q := @Or.inr P Q q
theorem use (P Q : Prop) (h : P ↔ Q) : P → Q := @Iff.mp P Q h
theorem back (P Q : Prop) (h : P ↔ Q) : Q → P := @Iff.mpr P Q h
theorem both (P Q : Prop) (f : P → Q) (g : Q → P) : P ↔ Q := @Iff.intro P Q f g
"""
    converted = native(connectives, '--port').decode()
    for line in connectives.splitlines():
        assert converted.count(' '.join(line.split()[:2]) + ' ') == 1, line
    check(converted)
    ordinary = connectives.replace('@And.intro Q P', 'And.intro').replace(
        '@And.right P Q', 'And.right').replace('@And.left P Q', 'And.left').replace(
        '@And.left Q R', 'And.left').replace('@And.right P (Q ∧ R)', 'And.right').replace(
        '@True.intro', 'True.intro')
    for head in ('Iff.mp', 'Iff.mpr', 'Iff.intro'):
        ordinary = ordinary.replace(f'@{head} P Q', head)
    assert native(native(ordinary, '--port').decode(), '--proof-frame') == native(converted, '--proof-frame')
    native(connectives.replace('@And.right', '@And.left'), '--port', error='swap failed type checking')
    native(connectives.replace('P ∨ Q', 'P ∨'), '--port', error='invalid term syntax')

    witness = ('theorem witness (A : Type) (P : A -> Prop) (x : A) (h : P x) : '
               '∃ y : A, P y := @Exists.intro A P x h\n')
    eliminate = ('theorem eliminate (A : Type) (P : A -> Prop) (R : Prop) (h : ∃ (x : A), P x) '
                 '(k : ∀ (x : A), P x -> R) : R := @Exists.elim A P R h k\n')
    converted = native(witness + eliminate, '--port').decode()
    for name in ('def Exists', 'theorem Exists_intro', 'theorem Exists_elim',
                 'theorem witness', 'theorem eliminate'):
        assert converted.count(name + ' ') == 1, converted
    check(converted)
    for bad in (witness.replace('intro', 'introX'), eliminate.replace('elim A', 'elim_ A'),
                witness.replace('witness', 'Exists_intro'), eliminate.replace('eliminate', 'Exists_elim'),
                witness.replace('y : A,', '(y z : A),'), witness.replace('y : A,', 'True : A,')):
        native(bad, '--port', error='explicit Lean declarations')
    for bad in (witness.replace('x h', 'x x'), witness.replace('y : A, P y', 'P : A, P P')):
        native(bad, '--port', error='witness failed type checking')
    native(eliminate.replace('R h k', 'R k h'), '--port', error='eliminate failed type checking')

    (tmp/'Logic.form').write_text(logic)
    live = r"""import Logic
import Equality
theorem swap (P Q : Prop) (h : P /\ Q) : Q /\ P := by tauto
theorem contra (P Q : Prop) : (P -> Q) -> ~Q -> ~P := by tauto
theorem liftProp (A : Type) (x y : A) (P : A -> Prop) (h : Eq A x y) (hx : P x) : P y := by rw [<- h]; exact hx
theorem liftFun (A B : Type) (x y : A) (h : Eq A x y) (f : A -> B) : Eq B (f x) (f y) := by rw [h]
"""
    check(live, imported=declarations(logic) + declarations(equality))
    check(live + r'theorem em (P : Prop) : P \/ ~P := by tauto', 'invalid or excessive structured proof')
    check(live.replace(': P y :=', ': P x :='), 'invalid or excessive equality proof')

    def wide(n):
        names = ' '.join(f'x{i}' for i in range(n))
        return f'def wide ({names} : Prop) : Prop := x0'

    check(wide(1024))
    check(wide(4096))
    check(wide(4097), 'invalid or excessive module source or proof expansion')
    # The named witness solves the preceding hole from the last argument.
    # An inline lambda instead forces all 4096 slots through result matching.
    names = ' '.join(f'b{i}' for i in range(4094))
    spine = ('def Pr : Prop := forall (P : Prop), P -> P\n'
             'theorem witness : Pr := fun (P : Prop) (p : P) => p\n'
             f'theorem wide ({names} R : Prop) (h : R) : R := h\n'
             'theorem use : Pr := wide ' + 'Pr '*4094)
    for tail in (' witness', ' (fun (Q : Prop) (q : Q) => q)'):
        assert native(spine + '_' + tail, '--proof-frame') == native(spine + 'Pr' + tail, '--proof-frame')
    # Cross the old 1536-frame ceiling using real binders, not just parens.
    # Replay the alias below them, with and without a same-named shadow.
    deep = ('def id {A : Type} (x : A) : A := x\n'
            'def use (A : Type) (x : A) : ' + 'A -> '*3000 + 'A := '
            'let a := x; fun ' + '(x : A) '*3000 + '=> id a\n')
    explicit = deep.replace('let a := x; ', '').replace('(x : A) '*3000, '(y : A) '*3000)
    assert native(deep, '--proof-frame') == native(explicit.replace('id a', '@id A x'), '--proof-frame')
    native('def depth : Type := ' + '('*4097 + 'Prop' + ')'*4097, '--proof-frame', error='term too deep')
    shadow = ('theorem deep (P Q : Prop) (x : P) (y : Q) : Q := ' +
              'let x : P := x; ' * 150 + 'let x : Q := y; x')
    check(shadow)
    check(shadow.replace('let x : Q', 'let z : Q'), 'deep failed type checking')

    permissions = (kernel/'Permissions.form').read_text()
    native(permissions, '--proof-frame')
    for extra in ('6', '7', '6; 7'):
        widened = permissions.replace('; 5\n', f'; 5; {extra}\n', 1)
        native(widened, '--proof-frame', error='invalid or excessive structured proof script')
        keys = extra.replace(';', '')
        native(widened.replace('| 4 5 =>', f'| 4 5 {keys} =>'), '--proof-frame',
               error='PermSafe failed type checking')

    scoped = ('namespace Kernel.Frame\nsection Fields\n/-- endpoint equality -/\n'
              'private theorem same (Carrier : Type) (registerNumber : Carrier) : '
              'registerNumber = registerNumber := rfl\nend Fields\nend Kernel.Frame\n')
    converted = native(scoped, '--port').decode()
    check(converted)
    for bad in (scoped.replace('end Fields', 'end Field'), scoped.replace('end Kernel.Frame', ''),
                scoped + 'end Stray\n', 'import Init\n' + scoped):
        native(bad, '--port', error='explicit Lean declarations')
    native(equations.replace('x = z', 'z = x'), '--port', error='explicit Lean declarations')
    native(equations.replace('(x : A)', '(x : A) (y : Prop)').replace('x = x', 'x = y'),
           '--port', error='explicit Lean declarations')
    for bad in (lean + 'axiom fake : Prop', lean.replace('exact h', 'assumption')):
        native(bad, '--port', error='explicit Lean declarations')

    script = ('theorem go (P Q : Prop) (f : P -> Q) : P -> Q := by\n'
              '  intro x; apply f; assumption\n')
    plain = native(script, '--port').decode()
    typed = native(script.replace('intro x', 'intro (x : P)'), '--port').decode()
    assert plain == typed and '=> f ( x)' in plain, plain
    check(plain)
    check(typed)
    for bad in (script.replace('intro x', 'intro (x : Q)'), script.replace('apply f; ', '')):
        native(lean + bad, '--port', error='go failed type checking')
    native(script.replace('assumption', 'assumption; exact x'), '--port',
           error='explicit Lean declarations')

    system = 'system\nproc diff x y\nlocal z\nz = x - y\nreturn z\nend\n'
    assembly = native(system, '--assembly')
    assert b'fk_2_diff:' in assembly and b'cmovbq' in assembly, assembly
    reference = tmp/'expected.s'
    reference.write_bytes(assembly)
    check(system + translated, unverified=True)
    assert native(system + translated, '--proof-frame') == frame
    native(system.replace('return z', 'return bad') + translated, '--proof-frame',
           error='invalid statement')
    assert native(system + translated, '--assembly', '--reference', reference) == assembly
    native(system.replace(' - ', ' -% '), '--assembly', '--reference', reference,
           error='differs from bootstrap reference')
    native(system + image, '--assembly', error='invalid term syntax')
    native(system + translated.replace(':= h', ':= P'), '--assembly', error='keep failed')
    for bad in ('retrun x', 'return typo', 'call diff 1 2 3 4 5 6 7\nreturn x'):
        native(system.replace('return z', bad), '--assembly', error='invalid statement')
    native(system.replace('return z', f'return {full + 1}'), '--assembly', error='invalid system')
    native(system.replace('return z', 'goto missing'), '--assembly', error='invalid system')
    for bad in ('machine nop; .include "bad"', 'proc f a b c d e f g\nreturn a\nend',
                'proc f\na:\na:\nreturn 1\nend',
                'proc f\na:\nreturn 1\nend\nproc g\ngoto a\nend'):
        native(system + bad + '\n', '--assembly', error='invalid system')

    for keyword in ('layout', 'policy', 'structure', 'inductive'):
        check(f'theorem foo (P : Prop) ({keyword} : P -> P) (h : P) : P :=\n  {keyword} h')

    chain = ('theorem chain (P Q R : Prop) (f : Q -> R) (g : P -> Q) : Q -> P -> R := by\n'
             '  intro (q : Q); intro (x : P); apply f; apply g;\n'
             '  let y : P := x; have h : P := y; exact h\n')
    check(chain)
    check(chain.replace(':= y', ':= f'), 'chain failed type checking')
    script_error = 'invalid or excessive structured proof script'
    check('theorem arrows (P Q : Prop) : (P -> Q) -> P -> Q := by intro f x; apply f; exact x')
    grouped = 'theorem grouped : forall (A B : Prop) (x : A), A := by intro A B x; exact x'
    check(grouped)
    for bad in (grouped.replace('intro A B', 'intro B A'),
                'theorem clash (P : Prop) : P -> P := by intro P; exact P',
                'theorem repeat (P : Prop) : P -> P -> P := by intro x x; exact x',
                'theorem capture (P : Prop) : P -> forall (h : P), P := by intro h; exact fun (x : P) => x'):
        native(bad, '--proof-frame', error=script_error)

    check(chain + '  ; exact x', script_error)
    identity = 'theorem keep (P Q : Prop) (h : P) : P := by assumption'
    check(identity)
    check(identity.replace(': P :=', ': Q :='), script_error)

    # Independent byte expectations include internal padding and tail rounding.
    layout = 'layout Packet where tag : 1; data : 8; tail : 2\n'
    offsets = ('def Offset : Type2 := forall (X : Type1), (X -> X) -> X -> X\n'
               'def At (a b : Offset) : Prop := forall (P : Offset -> Prop), P b -> P a\n'
               'theorem same (o : Offset) : At o o := by intro (P : Offset -> Prop); intro (h : P o); exact h\n'
               'theorem dataAt : At Packet_data 8 := same 8\n'
               'theorem sizeAt : At Packet_size 24 := same 24\n')
    (tmp/'Packet.form').write_text(layout)
    check('import Packet\n' + offsets, imported=4)  # three fields and size
    check(layout + offsets.replace('Packet_data 8', 'Packet_data 1'), 'dataAt failed')
    access = ('system\nproc touch p\nlocal z\nz = load64 p Packet_data\n'
              'store16 p z Packet_tail\nreturn z\nend\n')
    asm = native('import Packet\n' + access + offsets, '--assembly')
    assert asm == native(access + layout + offsets, '--assembly')
    assert b'movq 8(%rax),%rax\n' in asm and b'movw %cx,16(%rax)\n' in asm, asm

    bits = 'bitlayout Bits where lo : 63; hi : 1\nbitlayout Word where all : 64\n'
    (tmp/'Bits.form').write_text(bits)
    facts = offsets.split('theorem dataAt')[0] + ''.join(
        f'theorem at_{name} : At {name} {value} := same {value}\n'
        for name, value in [('Bits_lo', 0), ('Bits_lo_width', 63), ('Bits_hi', 63),
                            ('Bits_hi_width', 1), ('Bits_size', 64), ('Word_all_width', 64)])
    check('import Bits\n' + facts, imported=11)
    masks = 'system\n'
    for name in ('Bits_lo', 'Bits_hi', 'Word_all'):
        masks += f'proc read_{name}\nlocal z\nz = {name}_mask\nreturn z\nend\n'
    packed = 'import Bits\n' + masks + facts
    assembly = native(packed, '--assembly')
    assert assembly == native(masks + bits + facts, '--assembly')
    for mask in ((1 << 63) - 1, 1 << 63, (1 << 64) - 1):
        assert f'movq $0x{mask:016x},%rax\n'.encode() in assembly, assembly
    for mode in ('--assembly', '--proof-frame'):
        native(masks + bits.replace('63', '62') + facts, mode, error='at_Bits_lo_width failed')
        for fields in ('x : 0', 'x : 65', 'x : 64; y : 1', 'size : 1', 'x : 1; x : 1',
                       'x : 1; x_width : 2', 'x_mask : 2; x : 1', 'x : 1;'):
            native(packed + f'bitlayout Bad where {fields}\n', mode,
                   error='invalid or excessive native byte layout')

    # Compare closed literals under shadowing binders to explicit selector trees.
    word = 'def Word64 : Type1 := forall (X : Type), ' + '(X -> X -> X) -> ' * 6 + 'X -> X -> X\n'
    binders = '(X : Type) (b5 b4 b3 b2 b1 b0 : X -> X -> X) (t f : X)'
    probe = word + f'def probe {binders} : Word64 := '
    alternating = '(b0 f t)'
    for level in range(1, 6):
        alternating = f'(b{level} {alternating} {alternating})'
    for value, tree in [
        ('0x0', 'f'), ('0xffffffffffffffff', 't'),
        ('0x1', 'b5 (b4 (b3 (b2 (b1 (b0 t f) f) f) f) f) f'),
        ('0x8000000000000000', 'b5 f (b4 f (b3 f (b2 f (b1 f (b0 f t)))))'),
        ('0xaaaaaaaaaaaaaaaa', alternating),
    ]:
        assert native(probe + value, '--proof-frame') == native(
            probe + f'fun {binders} => {tree}', '--proof-frame')
    for bad in ('0x', '0xg', '0x10000000000000000'):
        native(probe + bad, '--proof-frame', error='invalid term syntax')

    reflected = ('import Bits\nmask Seed 0x3\n'
                 'mask Ends Bits_hi_mask | Seed\nmask Trim Ends ^ 0x2\n'
                 'mask Result Word_all_mask & Trim\n')
    law = ('def low (X : Type) (a b : X) : X := a\n'
           'def first (w : Word64) (X : Type) (t f : X) : X := w X ' + '(low X) ' * 6 + 't f\n'
           'theorem agrees (X : Type) (t f : X) (P : X -> Prop) (h : P t) : '
           'P (first Result X t f) := h\n')
    reader = 'proc readResult\nreturn Result\nend\n'
    module = tmp/'Reflected.form'
    module.write_text(reflected)
    program = 'import Reflected\nsystem\n' + reader + word + law
    assert b'movq $0x8000000000000001,%rax\n' in native(program, '--assembly')
    native(program, '--proof-frame')
    for mode in ('--assembly', '--proof-frame'):
        module.write_text(reflected.replace('Seed 0x3', 'Seed 0x2'))
        native(program, mode, error='agrees failed type checking')
        for expr in ('0x', '0xg', '0x10000000000000000', '0x1 | 0x10000000000000000',
                     '0x1 |', '0x1 + 0x2', '0x1 & 0x2 | 0x3', '1', '1 ^ Seed', 'Seed & 1',
                     'Later | Seed', 'Bits_hi_width | Seed', 'Seed ^ Bits_hi', 'Missing & Seed'):
            module.write_text(reflected + f'mask Bad {expr}\nmask Later 0x1\n')
            native(program, mode, error='invalid or excessive reflected mask')
        for forged in ('def Fake : Word64 := 0x1\n', 'const Fake 0x1\n',
                       'def Fake : Word64 := 0x1\nconst Fake 0x1\n'):
            module.write_text(reflected + word + forged + 'mask Bad Fake | Seed\n')
            native(program.replace(word, ''), mode, error='invalid or excessive reflected mask')

    # Imported word clauses have both a procedure and a packed observation.
    (tmp/'Words.form').write_bytes((ROOT/'scripts/kernel/Words.form').read_bytes())
    functions = tmp/'Functions.form'
    prelude = 'import Words\nimport Bits\nmask Seed 0x1\n'
    steps = ['a = x << Bits_hi', 'b = a >> 63', 'c = b ^ Seed', 'd = c | x', 'e = d & Seed']
    definition = prelude + 'word low x where ' + '; '.join(steps) + '; return e\n'
    functions.write_text(definition)
    caller = 'proc use x\nlocal word\nword = x\nreturn word\nend\n'
    manual = 'system\nproc low x\nlocal a b c d e\n' + '\n'.join(steps) + '\nreturn e\nend\n'
    program = 'import Functions\nsystem\n' + caller
    laws = ('theorem result : WSame (low 0x2) Seed := by rfl\n'
            'theorem chain (x y z : W64) (h : WSame x y) (k : WSame z y) : '
            'WSame x z := by rw [h, <- k]\n')
    expected = native('import Bits\n' + manual + caller + 'mask Seed 0x1\n', '--assembly')
    assert native(program + laws, '--assembly') == expected

    # Calls read the callee before binding the result, even across imports.
    functions.write_text(definition + 'word pick a b c d e f where return f\n')
    calls = ['a = call low x', 'b = call mix a 0x2', 'pick = call pick x Seed a 0x3 y b']
    composed = (program + 'word mix x y where call = x ^ y; return call\n'
                'word compose x y where ' + '; '.join(calls) + '; return pick\n')
    exact = ('theorem composition (x y : W64) : WSame (compose x y) '
             '(pick x Seed (low x) 0x3 y (wXor (low x) 0x2)) := by rfl\n')
    procedures = (manual + 'proc pick a b c d e f\nreturn f\nend\n'
                  'proc mix x y\nlocal call\ncall = x ^ y\nreturn call\nend\n'
                  'proc compose x y\nlocal a b pick\n' + '\n'.join(calls) + '\nreturn pick\nend\n')
    assert native(composed + exact, '--assembly') == native(
        'import Bits\n' + procedures + caller + 'mask Seed 0x1\n', '--assembly')
    native(composed + exact, '--proof-frame')
    functions.write_text(definition)

    # Every legal arity, both step limits and all decimal shift counts.
    clauses = ''.join(f'word last{i} {" ".join("abcdef"[:i])} where return {arg}\n'
                      for i, arg in enumerate('abcdef', 1))
    for op, value, expected, name in [('<<', 'Seed', 'Bits_hi_mask', 'left'),
                                       ('>>', 'Bits_hi_mask', 'Seed', 'right')]:
        clauses += (f'word {name} x where a = x {op} 0; b = a {op} 63; return b\n'
                    f'theorem {name}Edge : WSame ({name} {value}) {expected} := by rfl\n')

    def shifts(start, count):
        body = ''.join(f'x{i+1} = x{i} >> {start+i}; ' for i in range(count))
        return f'word shift{start} x0 where {body}return x{count}\n'

    native(prelude + clauses + shifts(0, 32) + shifts(32, 32), '--proof-frame')
    native(program + 'const Plain 1\nword good x where return x\n', '--assembly')
    for mode in ('--assembly', '--proof-frame'):
        functions.write_text(definition.replace('b ^ Seed', 'b & Seed'))
        native(program + laws, mode, error='result failed type checking')
        functions.write_text(definition)
        native(program + 'theorem raw (x y : W64) (h : WSame x y) (P : W64 -> Prop) '
               '(p : P x) : P y := h P p\n', mode, error='raw failed type checking')
        invalid = ['word bad where return Seed', 'word bad a b c d e f g where return a',
                   'word bad x x where return x', 'word bad Seed where return Seed',
                   'word Bits_hi x where return x', shifts(0, 33)]
        invalid += ['word bad x where ' + body for body in (
            'return missing', 'return x | Seed', 'return x junk', 'return Bits_hi', 'return Plain',
            'x = x | Seed; return x', 'a = x & x; a = x | x; return a',
            'a = b ^ x; b = x & x; return a', 'a = a & x; return a',
            'Bits_hi = x & x; return x', 'Seed = x | x; return x',
            'a = x & x | x; return a', 'a = x & x return a', 'a = x + x; return a')]
        invalid += [f'word bad x where a = x {expr}; return a' for expr in (
            '& Bits_hi', '| Plain', '^ 1', '<< x', '>> Seed', '<< Plain', '>> Bits_size',
            '<< 64', '>> 01', '<< 0x1', '>> -1', '<<< 1', '>> 1@')]
        invalid += [f'word bad x where a = call {expr}; return a' for expr in (
            'low', 'low x x', 'low x | Seed', 'low missing', 'low Bits_hi', 'low Plain',
            'low 1', 'low low', 'bad x', 'use x', 'Seed x', 'Plain x', 'wFlip x', 'missing x')]
        invalid += ['word bad low where a = call low Seed; return a',
                    'word bad x where low = x | Seed; a = call low x; return a',
                    'word bad x where a = call later x; return a\nword later x where return x',
                    'policy Flag where 1\nword bad x where a = call Flag x; return a']
        for bad in invalid:
            native(program + 'const Plain 1\n' + bad + '\n', mode, error='invalid or excessive word function')

    # Folded values use fixed-width hexadecimal even in raw machine text.
    prefix = 'import Bits\nsystem\n'
    folded = ('const Full Bits_hi_mask | Bits_lo_mask\n'
              'const Low 18446744073709551615 ^ Bits_hi_mask\n'
              'const Off Low & 24\n')
    literal = ('const Full 0xffffffffffffffff\nconst Low 0x7fffffffffffffff\n'
               'const Off 0x0000000000000018\n')
    uses = ('machine mov $@{Low},%rax\nproc get p\nlocal z\n'
            'z = load64 p Off\nreturn Full\nend\n')
    expected = native(prefix + literal + uses, '--assembly')
    assert native(prefix + folded + uses, '--assembly') == expected
    assert b'mov $0x7fffffffffffffff,%rax\n' in expected
    assert b'movq 0x0000000000000018(%rax),%rax\n' in expected
    assert b'movq $0xffffffffffffffff,%rax\n' in expected

    for expr in ('1 |', '| 1', '1 || 2', '1 + 2', '1 | 2 & 3', '1 ^ 2 8',
                 '18446744073709551616 & 0', '0 | 0x10000000000000000',
                 'Typed & 1', '0 ^ Typed', 'Missing | 1', '1 & Bad', 'Later ^ 1'):
        native(prefix + f'const Typed 8 8\nconst Bad {expr}\nconst Later 1\n' + literal + uses,
               '--assembly', error='invalid system declaration')
    boundary = folded.replace('Low & 24', '0 | 2147483647')
    assert native(prefix + boundary + uses, '--assembly') == native(
        prefix + literal.replace('00000018', '7fffffff') + uses, '--assembly')
    for expr in ('0 | 2147483648', 'Full & Full'):
        native(prefix + folded.replace('Low & 24', expr) + uses, '--assembly',
               error='z = load64 p Off\ninvalid statement')

    family = '''def Count : Type2 := forall (X : Type1), (X -> X) -> X -> X
def M (a : Count) : Prop := forall (P : Count -> Prop), P a -> P a
inductive Trail : Count -> Prop where
  | start : Trail 0
  | step (a : Count) (p : Trail a) : Trail a
'''
    (tmp/'Trail.form').write_text(family)
    header = ('theorem follow (base : M 0) (n : Count) '
              '(h : Trail n) : M n := ')
    script = header + 'by induction h using Trail M with | start => base | step a ih => ih\n'
    term = header + 'h M base (fun (a : Count) (ih : M a) => ih)\n'
    frame = native(family + term, '--proof-frame')
    assert native('import Trail\n' + script, '--proof-frame') == frame
    assert native(packed + family + script, '--assembly') == assembly
    for old, new in [('step a ih', 'start a ih'), ('step a ih', 'step a'),
                     ('| step a ih => ih', ''), ('step a ih', 'step a base'),
                     ('step a ih', 'step a a'), ('using Trail', 'using Other'),
                     ('induction h', 'induction base'), ('with |', 'with ')]:
        native(family + script.replace(old, new), '--proof-frame', error='invalid or excessive structured proof script')
    native(family + script.replace('=> ih', '=> base'), '--proof-frame',
           error='follow failed type checking')

    projections = family + 'theorem M_field (a : Count) (p : M a) : M a := p\n'
    dotted = script.replace('=> ih', '=> ih.field')
    explicit = term.replace('=> ih', '=> (M_field a ih)')
    assert native(projections + dotted, '--proof-frame') == native(
        projections + explicit, '--proof-frame')
    native(projections + dotted.replace('ih.field', 'ih.missing'), '--proof-frame',
           error='unknown term name')
    for old, new in [('ih.field', 'ih.'), ('ih.field', 'ih.field.more'),
                     ('ih.field', 'a.field'), ('step a ih', 'step M_field ih'),
                     ('ih.field', '(fun (ih : M a) => ih.field) ih')]:
        native(projections + dotted.replace(old, new), '--proof-frame', error=script_error)

    # Compare both sources of width metadata against the same untyped offset.
    (tmp/'Widths.form').write_text('layout Cell where a : 1; b : 2; c : 4; d : 8\n')
    def touch(offset, load, store):
        return (f'proc touch p\nlocal z\nz = load{load} p {offset}\n'
                f'store{store} p z {offset}\nreturn z\nend\n')

    for field, width, offset, read, write in (
        ('a', 1, 0, 'movzbq {addr},%rax', 'movb %cl,{addr}'),
        ('b', 2, 2, 'movzwq {addr},%rax', 'movw %cx,{addr}'),
        ('c', 4, 4, 'movl {addr},%eax', 'movl %ecx,{addr}'),
        ('d', 8, 8, 'movq {addr},%rax', 'movq %rcx,{addr}'),
    ):
        bits = width * 8
        expected = native(f'system\nconst Off {offset}\n' + touch('Off', bits, bits), '--assembly')
        for instruction in (read, write):
            assert instruction.format(addr=f'{offset}(%rax)').encode() in expected.splitlines(), expected
        for header, name in (('import Widths\nsystem\n', 'Cell_' + field),
                             (f'system\nconst Off {offset} {width}\n', 'Off')):
            assert native(header + touch(name, bits, bits), '--assembly') == expected
            # Error 733 reports the offending statement, not a declaration failure.
            for wrong in (8, 16, 32, 64):
                if wrong != bits:
                    for load, store, line in ((wrong, bits, 2), (bits, wrong, 3)):
                        body = touch(name, load, store)
                        native(header + body, '--assembly',
                               error=body.splitlines()[line] + '\ninvalid statement')
        assert native('import Widths\nsystem\n' + touch('Cell_size', bits, bits), '--assembly') == native(
            'system\n' + touch('16', bits, bits), '--assembly')
    for annotation in ('0', '3', '16', '01', 'x', '1 2', '18446744073709551617'):
        native(f'system\nconst Off 12 {annotation}\n' + touch('Off', 8, 8), '--assembly',
               error='invalid system declaration')

    emit = 'system\nmachine mov $@{Block_tag},%rax\nmachine mov $@{Block_size},%rcx\n'
    for origin in (0, 63, 64, 65, 79, 80, 432, 1080, 4396, 8191):
        absolute = f'layout Block at {origin} where tag : 1\n'
        assert native(emit + absolute, '--assembly') == (
            f'mov ${origin},%rax\nmov ${origin + 1},%rcx\n'.encode())
        # Check both the term declarations and the independent assembly.
        facts = (absolute + offsets.split('theorem dataAt')[0] +
                 f'theorem start : At Block_tag {origin} := same Block_tag\n'
                 f'theorem end : At Block_size {origin + 1} := same Block_size\n')
        check(facts, imported=2)
        check(facts.replace(f'Block_size {origin + 1}', f'Block_size {origin}'), 'end failed')
    # 65 unrelated large unary expansions used to exhaust the entire
    # hosted action frame before any proof could be checked.
    fields = '; '.join(f'b{i} : 1' for i in range(64))
    header = f'layout Late at 8128 where {fields}\n' + offsets.split('theorem dataAt')[0]
    check(header + 'theorem last : At Late_b63 8191 := same Late_b63\n', imported=65)
    check(header + 'theorem last : At Late_b63 8190 := same Late_b63\n', 'last failed')
    for origin, width in ((8192, 1), (8191, 2), ('01', 1)):
        native(emit + f'layout Block at {origin} where tag : {width}\n', '--assembly',
               error='invalid or excessive native byte layout')

    for slots, size in ((0, 0), (1, 16), (2, 16), (3, 32), (120, 960)):
        lines = ['system', 'proc frame' + (' arg' if slots else '')]
        for start in range(1, slots, 8):
            lines.append('local ' + ' '.join(f'v{i}' for i in range(start, min(start + 8, slots))))
        assembly = native('\n'.join(lines) + '\nreturn 0\nend\n', '--assembly')
        assert f'pushq %rbp\nmovq %rsp,%rbp\nsubq ${size:3},%rsp\n'.encode() in assembly, assembly

    # Pin both components independently of Value and the classifier.
    gate = 'dispatch Gate where here : 0 39; fsMeta : 2 3 6; last : 511\n'
    other = 'dispatch B where x : 0\n'
    (tmp/'Gate.form').write_text(gate)
    (tmp/'Other.form').write_text(other)
    pins = ('import Gate\n'
            'theorem zero : Gate_At Gate_K0 0 Gate_here := Gate_Here Gate_K0\n'
            'theorem middle : Gate_At Gate_K3 3 Gate_fsMeta := Gate_Here Gate_K3\n'
            'theorem top : Gate_At Gate_K511 511 Gate_last := Gate_Here Gate_K511\n')
    miss = ('import Other\ndef hole : B_Key := B_Pack' + ' B_Hi' * 9 + '\n'
            'theorem absent : B_At hole 511 B_Miss := B_Here hole\n')
    # Each table contributes 13 fixed declarations plus labels and occupied keys.
    check(pins + other, imported=22 + 15)
    check(miss + gate, imported=15 + 22)
    # The enclosing declaration already owns the final separator. An extra
    # blank row breaks adjacent tables, including transitive imports.
    check(gate + other, imported=22 + 15)
    check('import Gate\nimport Other\n', imported=22 + 15)
    (tmp/'Pair.form').write_text('import Gate\n' + other)
    check('import Pair\n', imported=22 + 15)
    for text, correct, wrong, name in ((pins, '0 Gate_here', '1 Gate_here', 'zero'),
                                       (pins, '511 Gate_last', '511 Gate_here', 'top'),
                                       (miss, '511 B_Miss', '511 B_x', 'absent')):
        native(text.replace(correct, wrong), '--proof-frame', error=name + ' failed type checking')
    native(miss + 'def missing : B_Key := B_K511', '--proof-frame', error='unknown term name')

    groups = '; '.join(f'g{i} : {i}' for i in range(40))
    full = f'dispatch Full where {groups}\n'
    (tmp/'Full.form').write_text(full)
    native('import Full\ntheorem last : Full_At Full_K39 39 Full_g39 := Full_Here Full_K39',
           '--proof-frame')
    native(f'dispatch G{"a" * 23} where x{"A" * 23} : 0\n', '--proof-frame')
    invalid = ['Gate when a : 1', 'Gate extra where a : 1', 'where a : 1']
    invalid += [f'{name} where a : 1' for name in ('gate', '1G', 'G_x', 'Gé', 'G' * 25)]
    invalid += ['Gate where ' + body for body in (
        '', 'a 1', ': 1', 'a :', 'a : 1;', 'a : ; b : 2', 'a : 1;; b : 2',
        'a : 1; a : 2', 'a : 1 1', 'a : 2 1', 'a : 1 3; b : 2 3 4', groups + '; more : 40',
        'A : 1', '1a : 1', 'a_b : 1', 'aé : 1', 'a' * 25 + ' : 1')]
    invalid += ['Gate where a : ' + key for key in (
        '00', '01', '-1', '+1', '0x1', '1x', '512', '18446744073709551616')]
    for bad in invalid:
        native('dispatch ' + bad + '\n', '--proof-frame', error='invalid or excessive dispatch declaration')

    # Inspect emission only, without running generated code.
    asm = native('import Full\nsystem\nproc route n\nlocal v\nv = call Full n\nreturn v\nend\n',
                 '--assembly')
    table = bytes(range(49, 89)) + b'0' * 472
    assert b'Full_Table:\n.asciz "' + table + b'"' in asm
    assert b'movq $512,%rcx\ncmpq %rcx,%rax\njae ' in asm and b'call fk_1_Full\n' in asm
    print('PASS: dispatch declaration bounds, reflected keys and misses, guarded table emission')

    # Finite policies: one ordered key set produces a checked eliminator,
    # typed membership evidence and a range-guarded executable predicate.
    pol = 'policy Modes where 0; 3; 63\n'
    (tmp/'Modes.form').write_text(pol)
    check('import Modes\ntheorem top : Modes 63 := Modes_63', imported=5)
    check(pol + 'theorem miss : Modes 62 := Modes_63', 'miss failed type checking')
    grouped = ('theorem group (f : forall (x : Modes_Key), Modes x) '
               '(n : Modes_Key) (h : Modes n) : Modes n := '
               'by finite_cases h using Modes (Modes) with | 0 3 => f ? | 63 => f 63')
    direct = grouped.split('by finite_cases')[0] + 'h Modes (f 0) (f 3) (f 63)'
    assert native('import Modes\n' + grouped, '--proof-frame') == native(pol + direct, '--proof-frame')
    for keys in ('0 2', '0', '3 0', '0 03'):
        native('import Modes\n' + grouped.replace('0 3 =>', keys + ' =>'), '--proof-frame', error=script_error)
    native(pol + grouped.replace('f ?', 'f 0'), '--proof-frame', error='group failed type checking')
    for keys in ('3; 2', '0; 0', '1;', '01', '64', '2; 3x', ';', '1;;2',
                 ';'.join(map(str, range(17)))):
        native(f'policy Modes where {keys}\n' + access, '--assembly',
               error='invalid or excessive native byte layout')
    chain = ('policy PageAllowed where 0; 3; 63\n'
             'policy FillRead within PageAllowed where 3; 63\n'
             'policy ReadOnly within FillRead where 63\n'
             'theorem allowed : PageAllowed 63 := FillRead_within 63 '
             '(ReadOnly_within 63 ReadOnly_63)\n')
    native(chain, '--proof-frame')
    native(chain.replace('3; 63', '3; 62', 1), '--proof-frame', error='unknown term name')
    native(chain.replace('FillRead_within 63', 'FillRead_within 3'), '--proof-frame',
           error='allowed failed type checking')
    for parent in ('PageAllowed extra', 'FillRead', 'P' * 55):
        native(f'policy FillRead within {parent} where 3\n', '--proof-frame',
               error='invalid or excessive native byte layout')
    proc = ('system\nproc callMode n\nlocal policy layout\npolicy = call Modes n\n'
            'layout\t= policy\nreturn layout\nend\n')
    compiled = native('import Modes\n' + proc, '--assembly')
    assert compiled == native(proc + pol, '--assembly')
    assert b'0x8000000000000009' in compiled and b'fk_1_Modes:' in compiled
    assert b'call fk_1_Modes\n' in compiled
    print('PASS: finite permission witnesses, guarded high-bit membership and keyword assignments')

    # Privileged assembly can use the exact same checked offsets, without
    # mirroring numbers in .set directives or trusting symbol resolution.
    raw = 'import Packet\nsystem\nconst Hex 0xAF\nmachine mov @{Packet_tail}-@{Packet_data}(%rsp),%rax\n'
    text = native(raw + 'machine mov $@{Hex},%rdx\n', '--assembly')
    assert text == b'mov 16-8(%rsp),%rax\nmov $0xAF,%rdx\n', text
    for name in ('@{Packet_unknown}', '@{packet_tail}', '@{1}', '@{}', '@{Packet_size'):
        native(raw.replace('@{Packet_tail}', name), '--assembly',
               error='invalid or excessive x86-64 assembly expansion')

    def flow(body, error=None):
        native('system\nproc path x\nlocal z\n' + body + 'return z\nend\n',
               '--assembly', error=error)

    missing = 'system local may be read before assignment'
    join = 'if x == 0 goto right\nz = 1\ngoto done\nright:\nz = 2\ndone:\n'
    flow(join)
    for assignment in ('z = 1\n', 'z = 2\n'):
        flow(join.replace(assignment, ''), 'return z\n' + missing)
    loop = 'loop:\nif x == 0 goto done\nz = x\nx = x - 1\ngoto loop\ndone:\n'
    flow('z = 0\n' + loop)
    flow(loop, missing)  # zero iterations
    flow('z = z + 1\n', missing)
    flow('goto done\nz = 1\ndone:\n', missing)
    boundary = 'invalid system declaration, label or procedure boundary'
    flow('goto missing\nz = 1\n', boundary)
    native(system + 'return z\n', '--assembly', error=boundary)
    print('PASS: structured scripts, imported layout proofs and SysV offsets, CFG initialization')

    # Raw backend ABI fixtures below have no source witnesses.
    obj = ('--unverified', '--object', 'leaf', '--return', '26')
    leaf = 'L 26 7\n'
    direct = native(leaf, *obj)
    # ELF text begins at 64. Check movabs 7 to RAX without executing code.
    assert direct.startswith(bytes.fromhex('7f454c46')) and bytes.fromhex('48b8') + struct.pack('<Q', 7) in direct[64:120]
    pressure = 'S ' * 12 + ' '.join(f'L {r} {r}' for r in range(12)) + ' ' + leaf
    spilled = native(pressure, *obj)
    assert spilled[64:87] == b'\x31\xc0' + b'\x50' * 21
    native(tiny, *obj, error='used return register')
    native(leaf + byte_fold + 'def quoted : ByteFold := @payload\n', *obj,
           error='invalid term syntax')
    print('PASS: checked port, system assembly, object homes and stack fallback')

    # A runtime arena is a distinct ABI, not a magic value in the numeric range.
    base = ('--unverified', '--object', 'arena', '--base')
    dynamic = (*base, 'arg3')
    entry = bytes.fromhex('53 55 41 54 41 55 41 56 41 57')
    load = 'R 16 0\n'
    pointer = native(load, *dynamic, '--return', '16')
    assert pointer[64:77] == entry + bytes.fromhex('49 89 d7')
    assert pointer == native(load, '--base', 'arg3', '--return', '16', '--object', 'arena', '--unverified')
    for gp in (0, 4096, 2**64-1):
        literal = native(load, *base, str(gp))
        assert literal[64:84] == entry + bytes.fromhex('49 bf') + struct.pack('<Q', gp)
        if gp == 0:
            assert literal == native(load, '--object', 'arena', '--unverified')
    for value in ('', 'arg', 'arg2', 'arg30', 'arg3 ', 'Arg3', 'arg3,1', '-1', str(2**64)):
        native(load, *base, value, error='usage: form')
    for options in (('--base', '0'), ('--base', 'arg3'), ('--kind', 'form'), ('--check',)):
        native(load, *dynamic, *options, error='usage: form')
    native(load, '--base', 'arg3', error='usage: form')
    conflict = 'reserves virtual register 2'
    for body in ('L 2 0', 'P 16 1 2', 'M 2 0 1', 'R 16 2', 'T 0 2', 'T 2 0',
                 'I 2 A 0 A 0', 'W 2 L 2 0', 'A 1 8 0 2 0', 'A 1 9 2 0 1'):
        native(body + '\n', *dynamic, error=conflict)
    native('L 2 0\n', *dynamic, '--return', '2', error=conflict)
    native(load, *dynamic, '--return', '2', error='used return register')
    # A used high register can return alone, not as either half of a pair.
    pair = 'S L 4 9 S L 5 3 L 16 7\n'
    native(pair, *dynamic, '--return', '16')
    for returns in ('4,5', '5,4'):
        native(pair, *dynamic, '--return', returns)
    for returns in ('4,16', '16,4', '4,4', '4,3', '2,4', '4,2'):
        native(pair, *dynamic, '--return', returns, error='used return register')
    # Immediate/padded fields may still be 2. Eleven usable homes, no spill.
    full = 'S ' * 10 + ' '.join(f'L {r} 2' for r in [0, 1, *range(3, 12)])
    native(full + '\n', *dynamic, '--return', '0,1')
    native('S L 12 2 ' + full + '\n', *dynamic, error='more register names')
    print('PASS: explicit arg3 base, numeric boundaries, reserved register and no spill')

    ledger = (ROOT/'FormLang/Ledger.form').read_text()
    check(ledger)
    check((ROOT/'FormLang/BoundLedger.form').read_text())
    check('theorem rename : (forall i. P[i]) -> forall j. P[j] by logic intro; exact 1')
    check('theorem share : (forall i. P[i]) -> forall j. P[j] & P[j] by logic '
          'intro; generalize a; split; at 1 a; exact 2; at 1 a; exact 2')
    check('theorem indexed : forall i. P[i] -> P[i] by logic generalize a; intro; exact 1\n'
          'theorem import_index : forall j. P[j] -> P[j] by logic use indexed; generalize b; at 1 b; exact 2')
    check('theorem bad : forall i. P[j] by logic intro', 'bound predicate index')
    check('theorem bad : forall i. P[i] by logic at 1 k', 'EARLIER_INDEX')
    check('theorem bad : forall i. P[i] by logic generalize k; generalize k', 'fresh')
    check('theorem bad : forall i. forall j. P[i] by logic intro', 'single index binder')
    check(sample, rows=True)
    check('F', 'no theorems')
    check('theorem fake : out1 = in1 by affine', 'missing or incomplete')
    check('theorem fake : P by logic exact 1', 'fake failed')
    run(ledger, 'missing Form program')
    run('F\ntheorem hidden : Holds[X] by logic induction Y; split', 'absent')
    run('F\ntheorem twice : Holds[X,X] by logic induction X; split', 'repetitions')
    run('F\ntheorem middle : Holds[Y,X] by logic induction X; split', 'first ledger')
    run('F\ntheorem syntax : Holds[X,] by logic intro', 'expected ledger name')
    run('F\ntheorem cycle : A by logic use cycle; exact 1', 'earlier logical theorem')
    run('F\ntheorem bad : A by logic exact 1\ntheorem next : A by logic use bad; exact 1',
        'bad failed')
    run(sample + 'theorem wrong : A by logic use double; exact 1', 'earlier logical theorem')
    run(sample + 'theorem identity : (A -> B) -> A -> B by logic intro; exact 1')
    for claim in (
        '((forall x. P[x]) -> A) -> forall y. P[y] -> A by logic '
        'intro; generalize a; intro; apply 1; generalize b; exact 2',
        # The right goal has no index when the index type is empty.
        '(forall i. A) -> (forall j. A) & A by logic '
        'intro; split; generalize x; at 1 x; exact 2; at 1 x; exact 2',
        'forall i. Holds[X] by logic induction X; split; generalize k; intro; exact 1; intro; exact 1',
        '(forall i. P[i]) -> forall j. Q[j] by logic intro; exact 1',
        'forall i. P -> P[i] by logic generalize k; intro; exact 1',
        'forall i. P[i] -> Q[i] by logic generalize k; intro; exact 1',
        'forall i. P[i] -> P[i] by logic generalize k; intro; at 1 k; exact 1',
        'P -> P by logic generalize k; exact 1',
        'Holds[X] by logic induction X; split; intro; exact 1; intro; exact 1',
        'Holds[X] by logic induction X; split; intro; exact 1',
        'Head -> Holds[X] by logic induction X; split; intro; intro; exact 2; intro; intro; split; exact 2; apply 1; exact 2',
        'Holds[X] -> Holds[Y] by logic intro; exact 1',
        'A -> B by logic intro; exact 1',
        'A -> A by logic intro',
        'A -> A by logic intro; exact 0',
        'A -> A by logic intro; exact 99999',
        'A -> A by logic intro; exact 1; exact 1',
        '(A -> A) & A by logic split; intro; exact 1; exact 1',
        '(A -> B) -> A -> C by logic intro; intro; apply 1; exact 2',
        '(A -> B) -> B by logic intro; cases 1; exact 3',
        'A & B by logic intro; exact 1',
        'A -> A by logic split; exact 1',
        '(A -> B) -> C -> B by logic intro; intro; mp 1 2; exact 3',
        '(A & B) -> A -> B by logic intro; intro; mp 1 2; exact 3',
        '(A -> B) -> B by logic intro; mp 1 0; exact 2',
    ):
        run('F\ntheorem invalid : ' + claim, 'invalid failed')
    run('F\ntheorem bad : (A -> A by logic intro; exact 1', 'closing parenthesis')
    print('PASS: native deduction, scoped contexts and negative controls')
    print('PASS: .form proof checking, erasure, RV64 wraparound and rejection controls')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        main(Path(directory))
