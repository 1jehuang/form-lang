"""Exhausting the kernel's fuel, heap or stacks is reported distinctly.

Definitions are folded constants, unfolded only on demand (lazy delta), so
a closed unary 2^47 can be stated and compared with itself or with a
one-step unfolding. Forcing its normal form still runs out of budget,
which must not be reported as a refutation ("failed type checking").
Small instances and genuine type errors keep their usual verdicts, and a
declaration's own budget does not leak into the next one.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

PRELUDE = '''import Native
def dbl : Nat -> Nat := natRec (fun (k : Nat) => Nat) zero (fun (k : Nat) (r : Nat) => succ (succ r))
def pow2 : Nat -> Nat := natRec (fun (k : Nat) => Nat) (succ zero) (fun (k : Nat) (r : Nat) => dbl r)
def n6 : Nat := succ (succ (succ (succ (succ (succ zero)))))
def n47 : Nat := add (add (add (add (add (add (add n6 n6) n6) n6) n6) n6) n6) (succ (succ (succ (succ (succ zero)))))
'''
BUDGET = 'failed: checker budget exhausted (fuel, heap or stack), not a refutation'


def main(binary=ROOT/'form'):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        shutil.copy(ROOT/'FormLang'/'Native.form', Path(tmp)/'Native.form')
        source = Path(tmp)/'Budget.form'

        def check(text):
            source.write_text(PRELUDE + text)
            return subprocess.run([binary, '--check', source], text=True,
                                  capture_output=True, timeout=120)

        ok = check('def small : Nat := pow2 n6\n'
                   'theorem self (P : Nat -> Prop) (h : P small) : P small := h\n'
                   'theorem unfolded (P : Nat -> Prop) (h : P small) : P (dbl (pow2 (succ (succ (succ (succ (succ zero))))))) := h\n')
        assert ok.returncode == 0, ok
        lazy = check('def big : Nat := pow2 n47\n'
                     'theorem self (P : Nat -> Prop) (h : P (pow2 n47)) : P (pow2 n47) := h\n'
                     'theorem big_self (P : Nat -> Prop) (h : P big) : P big := h\n'
                     'def bigger : Nat := succ big\n'
                     'theorem step (P : Nat -> Prop) (h : P bigger) : P (succ big) := h\n'
                     'theorem prop_pi (h : EqNat bigger bigger) : EqNat bigger (succ big) := h\n'
                     'def big2 : Nat := pow2 n47\n'
                     'theorem twins (P : Nat -> Prop) (h : P big2) : P big := h\n'
                     'theorem after (P : Nat -> Prop) (h : P n6) : P n6 := h\n')
        assert lazy.returncode == 0, lazy
        forced = check('def big : Nat := pow2 n47\n'
                       'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        assert forced.returncode != 0 and 'forced ' + BUDGET in forced.stderr, forced
        # Each declaration has its own fuel: cheap ones before and the
        # forced one are reported separately, the forced one as budget.
        perdecl = check('def big : Nat := pow2 n47\n'
                        'theorem cheap (P : Nat -> Prop) (h : P big) : P big := h\n'
                        'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        assert perdecl.returncode != 0 and 'cheap' not in perdecl.stderr, perdecl
        assert 'forced ' + BUDGET in perdecl.stderr, perdecl
        # natRec iota at n47 needs a full delta normal form: budget, not refutation.
        rec = check('def n46 : Nat := add (add (add (add (add (add (add n6 n6) n6) n6) n6) n6) n6) (succ (succ (succ (succ zero))))\n'
                    'theorem iota (P : Nat -> Prop) (h : P (pow2 n47)) : P (dbl (pow2 n46)) := h\n')
        assert rec.returncode != 0 and 'iota ' + BUDGET in rec.stderr, rec
        bad = check('theorem wrong (P : Nat -> Prop) (h : P n6) : P n47 := h\n')
        assert bad.returncode != 0 and 'wrong failed type checking' in bad.stderr, bad
        assert BUDGET not in bad.stderr, bad
        folded = check('def big : Nat := pow2 n47\n'
                       'theorem wrong (P : Nat -> Prop) (h : P big) : P (succ big) := h\n')
        assert folded.returncode != 0, folded
        # Theorems are opaque, so only a proposition may be one: a data
        # "theorem" would hide its value from conversion.
        data = check('theorem datum : Nat := succ (succ (succ zero))\n')
        assert data.returncode != 0 and 'datum failed type checking' in data.stderr, data
        # Lazy comparison gives up (different heads, no binders), so the
        # full delta normal form decides.
        deep = check('def k1 : Nat := pow2 n6\n'
                     'theorem deep (P : Nat -> Prop) (h : P (add k1 k1)) : P (pow2 (succ n6)) := h\n')
        assert deep.returncode == 0, deep
        # When lazy comparison fails, binders shared by both sides (same
        # kind, pointer-equal domain) are peeled before the full normal
        # form, so a huge hypothesis type is never normalized and a wrong
        # goal is refuted rather than reported as budget.
        shared = ('def big : Nat := pow2 n47\n'
                  'theorem shared_bad (n : Nat) (h : EqNat big big) (P : Nat -> Prop) (p : P (add n zero)) : P (succ n) := p\n')
        domain = 'theorem dom_bad (P : Nat -> Prop) (f : P zero -> Truth) : P n6 -> Truth := f\n'
        peel = ('a = [9939]\nb = [9940]\nnf_peel:\nif [a] != [b] goto nf_peel_fold\n'
                'if [a + 1] != [b + 1] goto nf_peeled\n')
        (Path(tmp)/'m1').mkdir()
        (Path(tmp)/'m2').mkdir()
        no_peel = build_mutant(binary, Path(tmp)/'m1', peel, 'a = [9939]\nb = [9940]\nnf_peel:\ngoto nf_peeled\n', 'term.form')
        no_domain = build_mutant(binary, Path(tmp)/'m2', peel, 'a = [9939]\nb = [9940]\nnf_peel:\nif [a] != [b] goto nf_peel_fold\n', 'term.form')
        for b, text, verdict in ((binary, shared, 'shared_bad failed type checking'),
                                 (no_peel, shared, 'shared_bad ' + BUDGET),
                                 (binary, domain, 'dom_bad failed type checking'),
                                 (no_domain, domain, 'checked dom_bad by term')):
            source.write_text(PRELUDE + text)
            r = subprocess.run([b, '--check', source], text=True, capture_output=True, timeout=300)
            assert verdict in r.stdout + r.stderr, (b, verdict, r)
        # An over-applied recursor (execL (x1 i) t) has its major at the
        # recursor's arity, not last. If that major unfolds to a
        # constructor, lazy comparison unfolds it there and contracts iota
        # instead of normalizing every minor (orangutan's ZzExecConvRepro).
        lst = ('def ML : Type := %type\ndef mnil : ML := %ctor\ndef mcons : Nat -> ML -> ML := %ctor\n'
               'def mlRec : forall (C : ML -> Type), C mnil -> (forall (i : Nat) (t : ML), C t -> C (mcons i t)) -> forall (l : ML), C l := %rec\n'
               'def m1 : Nat -> ML := fun (a : Nat) => mcons a mnil\n')
        over = lst + ('def exL : ML -> Nat -> Nat := mlRec (fun (l : ML) => Nat -> Nat) (fun (t : Nat) => t) (fun (i : Nat) (l : ML) (r : Nat -> Nat) (t : Nat) => r (add (pow2 n47) t))\n'
                      'theorem over (i t : Nat) (P : Nat -> Prop) (h : P (exL (m1 i) t)) : P (add (pow2 n47) t) := h\n')
        over_bad = lst + ('def exS : ML -> Nat -> Nat := mlRec (fun (l : ML) => Nat -> Nat) (fun (t : Nat) => t) (fun (i : Nat) (l : ML) (r : Nat -> Nat) (t : Nat) => r (succ t))\n'
                          'theorem over_bad (i t : Nat) (P : Nat -> Prop) (h : P (exS (m1 i) t)) : P t := h\n')
        (Path(tmp)/'m3').mkdir()
        last_arg = build_mutant(binary, Path(tmp)/'m3', 'if sub == q goto lazy_major_extra\np = node\ncut = sub\n',
                                'goto lazy_major_at_arity\n', 'term.form')
        # The major of execL-like recursors can be a partial recursor (pl)
        # applied to a constructor (pl (rcons r L)). The peek accepts it on
        # the argument path too, so iota fires instead of following the last
        # argument (orangutan's push_cons, 11s on 5b78b3bc).
        rl = ('def RL : Type := %type\ndef rnil : RL := %ctor\ndef rcons : Nat -> RL -> RL := %ctor\n'
              'def rlRec : forall (C : RL -> Type), C rnil -> (forall (r : Nat) (t : RL), C t -> C (rcons r t)) -> forall (l : RL), C l := %rec\n'
              'def pl : RL -> ML := rlRec (fun (l : RL) => ML) mnil (fun (r : Nat) (l : RL) (x : ML) => mcons r x)\n')
        push = over.replace('theorem over', 'theorem over0') + rl + (
            'theorem push_cons (r t : Nat) (L : RL) (P : Nat -> Prop) (h : P (exL (pl L) (add (pow2 n47) t))) : P (exL (pl (rcons r L)) t) := h\n')
        push_bad = push.replace('(pl L) (add (pow2 n47) t)', '(pl L) (add (pow2 n47) (succ t))').replace('push_cons', 'push_bad')
        (Path(tmp)/'m4').mkdir()
        # The same-recursor choice point at lazy_rigid (shared_major) also
        # recovers push_cons through its wider major reduction, so the
        # mutant drops both: one of the two must remain.
        unstuck = build_mutant(binary, Path(tmp)/'m4', 'if sub == q goto lazy_major_extra\np = node\n',
                               'if sub == q goto lazy_major_extra\nif [9935] != 2 goto lazy_major_at_arity\np = node\n', 'term.form')
        term = Path(tmp)/'m4'/'bootstrap'/'term.form'
        no_choice = term.read_text().replace('[9935] = 1\nif [a] != 9 goto lazy_major\n', '[9935] = 1\ngoto lazy_major\n', 1)
        assert no_choice != term.read_text()
        term.write_text(no_choice)
        r = subprocess.run([binary, '--rebuild', unstuck], cwd=Path(tmp)/'m4', text=True, capture_output=True, timeout=600)
        assert r.returncode == 0, r
        for b, text, verdict in ((binary, over, 'checked over by term'),
                                 (last_arg, over, 'over ' + BUDGET),
                                 (binary, over_bad, 'over_bad failed type checking'),
                                 (binary, push, 'checked push_cons by term'),
                                 (unstuck, push, 'push_cons ' + BUDGET),
                                 (binary, push_bad, 'push_bad ' + BUDGET)):
            source.write_text(PRELUDE + text)
            r = subprocess.run([b, '--check', source], text=True, capture_output=True, timeout=300)
            assert verdict in r.stdout + r.stderr, (b, verdict, r)
    print('PASS: lazy delta states 2^47; forcing it exhausts, distinct from refutation')
    choice(binary)
    iota_memo(binary)
    force_head(binary)
    shadow(binary)
    mutant(binary)
    imported(binary)
    shared_major(binary)
    nested_majors(binary)
    parametric_majors(binary)
    symbolic_controls(binary)


GARBAGE = '''def gdbl : Nat -> Nat := natRec (fun (k : Nat) => Nat) zero (fun (k : Nat) (r : Nat) => succ (succ r))
def gpow : Nat -> Nat := natRec (fun (k : Nat) => Nat) (succ zero) (fun (k : Nat) (r : Nat) => gdbl r)
def g16 : Nat := succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ (succ zero)))))))))))))))
theorem garbage (P : Nat -> Prop) (h : P (add (gpow g16) (succ zero))) : P (add (succ zero) (gpow g16)) := h
'''


def imported(binary):
    """A real case: X64Proof (camel's compiler glue, cb_post onwards) after
    its large import closure, once as written and once after a declaration
    that leaves a dirty heap. Both must check: a verdict may not depend on
    fuel spent, or garbage left, by the imports or earlier declarations.
    Before per-declaration fuel and collect-and-retry, cb_ih exhausted."""
    case = (ROOT/'FormLang'/'X64Proof.form').read_text()
    at = case.index('theorem cb_post')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        for path in (ROOT/'FormLang').glob('*.form'):
            shutil.copy(path, Path(tmp)/path.name)
        for name, text in (('Case', case), ('Dirty', case[:at] + GARBAGE + case[at:])):
            source = Path(tmp)/f'{name}.form'
            source.write_text(text)
            r = subprocess.run([binary, '--check', source], text=True,
                               capture_output=True, timeout=900)
            assert r.returncode == 0 and 'checked compile_correct_k by term' in r.stdout, (name, r.stderr)
    print('PASS: lemmas after a large import check, also after a dirty heap')


RETRY_BUG = 'failed: checker bug, retry stack differs from declaration start'


def build_mutant(binary, tmp, old, new, file='term.form'):
    """Rebuild the checker from a copy of bootstrap/ with one edit to file."""
    shutil.copytree(ROOT/'bootstrap', tmp/'bootstrap')
    term = tmp/'bootstrap'/file
    text = term.read_text()
    assert text.count(old) == 1, f'mutation site not found: {old!r}'
    term.write_text(text.replace(old, new))
    bad = tmp/'mutant'
    r = subprocess.run([binary, '--rebuild', bad], cwd=tmp, text=True,
                       capture_output=True, timeout=600)
    assert r.returncode == 0 and bad.exists(), r
    shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
    return bad


def run(binary, source, text):
    source.write_text(PRELUDE + text)
    return subprocess.run([binary, '--check', source], text=True,
                          capture_output=True, timeout=300)


def mutant(binary):
    """The retry asserts sp and floor equal their declaration-start values.
    A kernel that restores sp + 1 must abort with its own verdict, never
    reporting a refutation or exhaustion."""
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        bad = build_mutant(binary, tmp, 'floor = [9948]\nsp = [9947]\n',
                           'floor = [9948]\nsp = [9947] + 1\n')
        r = run(bad, tmp/'Budget.form', 'def big : Nat := pow2 n47\n'
                'theorem forced (P : Nat -> Prop) (h : P (add big zero)) : P (add zero big) := h\n')
        assert r.returncode != 0 and RETRY_BUG in r.stderr, r
        assert BUDGET not in r.stderr and 'failed type checking' not in r.stderr, r
    print('PASS: a broken retry stack restore aborts with its own verdict')


# orangutan's ps_hs1 at closed K (ZzKRepro), reduced to Native: the goal
# needs add (add K M) 2 = add K (mul 2 (succ r)) with K = 2^47. Matching
# the shared head add compares K with add K M, which can only fail by
# evaluating K. The checker must back out of that branch, unfold add
# instead, and unfold the folded majors 2 and mul so iota fires.
CHOICE = '''def mul : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) zero (fun (x : Nat) (r : Nat) => add r m) n
def n2 : Nat := succ (succ zero)
def K : Nat := pow2 {k}
theorem major (P : Nat -> Prop) (h : P (add K n2)) : P (succ (succ K)) := h
theorem assoc (P : Nat -> Prop) (r : Nat) (h : P (add K (add r n2))) : P (add (add K r) n2) := h
theorem ps_hs1 (P : Nat -> Prop) (r : Nat) (h : P (add K (mul n2 (succ r)))) : P (add (add K (mul n2 r)) n2) := h
'''
WRONG = 'theorem wrong (P : Nat -> Prop) (r : Nat) (h : P (add K (mul n2 (succ r)))) : P (add (add K (mul n2 r)) n6) := h\n'


def choice(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
        source = tmp/'Choice.form'
        r = run(binary, source, CHOICE.format(k='n47'))
        for name in ('major', 'assoc', 'ps_hs1'):
            assert f'checked {name} by term' in r.stdout, (name, r)
        # Still a refutation when K is small, never accepted when K is huge.
        r = run(binary, source, CHOICE.format(k='n6') + WRONG)
        assert r.returncode != 0 and 'wrong failed type checking' in r.stderr, r
        r = run(binary, source, CHOICE.format(k='n47') + WRONG)
        assert r.returncode != 0 and 'checked wrong' not in r.stdout, r
        # Mutant: no choice point, the shared head commits to its arguments.
        bad = build_mutant(binary, tmp, 'q = p + p + 9998\nif [q] == 0 goto lazy_rigid\n',
                           'q = p + p + 9998\nif [q] != 0 goto lazy_same_length\n'
                           'if [q] == 0 goto lazy_rigid\n')
        r = run(bad, source, CHOICE.format(k='n47'))
        assert r.returncode != 0 and BUDGET in r.stderr, r
    print('PASS: lazy conversion backs out of a same-head branch and reduces folded majors')


# camel's Lt three n260 (ZzHrRepro), reduced to Native: leb k n with an
# eagerly computed, unused recursive argument recomputes the same iota
# redexes binomial(n, k) times unless contractions are memoized.
LEB = '''def leb : Nat -> Nat -> Nat := fun (m : Nat) => natRec (fun (x : Nat) => Nat -> Nat) (fun (n : Nat) => succ zero)
  (fun (k : Nat) (r : Nat -> Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) zero (fun (j : Nat) (s : Nat) => r j) n) m
def n8 : Nat := succ (succ n6)
def n16 : Nat := add n8 n8
def N : Nat := pow2 {e}
'''


def iota_memo(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
        source = tmp/'Leb.form'
        ok = 'theorem le (P : Nat -> Prop) (h : P (succ zero)) : P (leb n16 N) := h\n'
        r = run(binary, source, LEB.format(e='n8') + ok)
        assert 'checked le by term' in r.stdout, r
        # Still a refutation: 2^3 < 16.
        r = run(binary, source, LEB.format(e='(succ (succ (succ zero)))') + ok)
        assert r.returncode != 0 and 'le failed type checking' in r.stderr, r
        # The closed-body beta shortcut can now discard s without doing
        # the recursive work, even with the iota cache disabled. Demand s
        # by cases, returning r j in either branch. Keep the original
        # positive and refutation above, and distinguish the cache itself.
        strict = LEB.replace('=> r j) n',
                             '=> natRec (fun (v : Nat) => Nat) (r j) '
                             '(fun (u t : Nat) => r j) s) n')
        assert strict != LEB
        r = run(binary, source, strict.format(e='n8') + ok)
        assert 'checked le by term' in r.stdout, r
        r = run(binary, source, strict.format(e='(succ (succ (succ zero)))') + ok)
        assert r.returncode != 0 and 'le failed type checking' in r.stderr, r
        bad = build_mutant(binary, tmp, 'if a < 2600000 goto iota_plain\n', 'goto iota_plain\n')
        r = run(bad, source, strict.format(e='n8') + ok)
        assert r.returncode != 0 and BUDGET in r.stderr, r
    print('PASS: iota contractions are memoized, leb k n is not binomial')


# orangutan's P3T (X64AbiS r0G), reduced to Native: applying h : T P
# where T unfolds to a Pi whose body holds a folded huge constant. Forcing
# the type must unfold only the head, else the instantiated body is
# normalized and no longer pointer-equal to the folded expected type.
FORCE = '''def K : Nat := pow2 n47
def T : (Nat -> Prop) -> Prop := fun (P : Nat -> Prop) => forall (q : Nat), P (add K q)
theorem inst (P : Nat -> Prop) (h : T P) (q : Nat) : P (add K q) := h q
theorem lit (P : Nat -> Prop) (h : T P) : P (add K n6) := h n6
'''


def force_head(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
        source = tmp/'Force.form'
        r = run(binary, source, FORCE)
        for name in ('inst', 'lit'):
            assert f'checked {name} by term' in r.stdout, (name, r)
        r = run(binary, source, FORCE + 'theorem wrong (P : Nat -> Prop) (h : T P) : P (add K zero) := h n6\n')
        assert r.returncode != 0 and 'checked wrong' not in r.stdout, r
        # Mutant: force by full delta normal form.
        bad = build_mutant(binary, tmp, 'node = [p]\nforce_head:\n', 'node = [p]\ngoto force_nf\nforce_head:\n')
        r = run(bad, source, FORCE)
        assert r.returncode != 0 and BUDGET in r.stderr, r
    print('PASS: forcing a type to a Pi unfolds only its head')



# camel's KgDK/kg_db_elim exhausted before head-only force, with binders
# u i b named like the applied arguments of `k u i b`. Observed: the
# name was a red herring (renamed and unrenamed both exhaust on the
# fe355d02 form and both check now). Shadowing must stay sound: an inner
# binder hides an outer one of the same name, also as an applied argument.
SHADOW = '''def ZrD : Nat -> Prop := fun (x : Nat) => forall (x : Nat), EqNat x x
def ZrS : Nat -> Prop := fun (x : Nat) => forall (x : Nat), EqNat zero x
def ZrK : Nat -> Prop := fun (a : Nat) => forall (u : Nat) (i : Nat), EqNat u i -> EqNat i u
theorem zr_d : ZrD n6 := fun (x : Nat) (P : Nat -> Prop) (h : P x) => h
theorem zr_k (u : Nat) (k : ZrK u) (i : Nat) : EqNat u i -> EqNat i u := k u i
'''
SHADOW_BAD = (
    'theorem zr_s : ZrS zero := fun (y : Nat) (P : Nat -> Prop) (h : P zero) => h\n',
    'theorem zr_k2 (u : Nat) (i : Nat) (k : ZrK u) : EqNat u i -> EqNat u u := k u i\n',
)
SHADOW_BARE = '''def ZrP : Prop -> Prop := fun (x : Prop) => forall (x : Prop), x
theorem zr_p (t : Prop) (h : t) : ZrP t := fun (y : Prop) => h
'''


def shadow(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        shutil.copy(ROOT/'FormLang'/'Native.form', tmp/'Native.form')
        source = tmp/'Shadow.form'
        r = run(binary, source, SHADOW)
        assert r.returncode == 0 and 'checked zr_k by term' in r.stdout, r
        for bad in SHADOW_BAD:
            r = run(binary, source, SHADOW + bad)
            assert r.returncode != 0 and 'failed type checking' in r.stderr, (bad, r)
        # Mutant: a binder whose name is already bound does not shadow it.
        # Native itself no longer checks under it, so use import-free source.
        bad = build_mutant(binary, tmp, '[scope + 10000] = [slot + 3]\n[slot + 3] = scope\nanonymous_scope:\n',
                           '[scope + 10000] = [slot + 3]\nif [slot + 3] != 0 goto anonymous_scope\n[slot + 3] = scope\nanonymous_scope:\n',
                           'parse.form')
        bare = tmp/'Bare.form'
        bare.write_text(SHADOW_BARE)
        for b, verdict in ((binary, 'zr_p failed type checking'), (bad, 'checked zr_p by term')):
            r = subprocess.run([b, '--check', bare], text=True, capture_output=True, timeout=300)
            assert verdict in r.stdout + r.stderr, (b, r)
    print('PASS: an inner binder shadows an outer one of the same name')



SHARED_MAJOR = '''import X64AbiW
theorem zz_fr_direct (base : N) (t0 : XSt) : FFrame (wframe (val (xr t0 RSP))) (mmem (xm (tPu t0))) (xset (tPu t0) GP base) :=
  fun (p : N) (hp : wframe (val (xr t0 RSP)) (val p)) => eq_refl (val (mmem (xm (tPu t0)) p))
'''


def shared_major(binary):
    """Same recursor head on both sides with a major that is a folded
    definition over a shared state (mmem (xm (xset T GP b)) p against
    mmem (xm T) p): lazy conversion must reduce the outer majors and keep
    T = tPu t0 folded. Without the choice point at lazy_rigid it falls
    back to normalizing T and exhausts the budget."""
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        tmp = Path(tmp)
        bad = build_mutant(binary, tmp, '[9935] = 1\nif [a] != 9 goto lazy_major\n',
                           '[9935] = 1\ngoto lazy_major\n')
        for path in (ROOT/'FormLang').glob('*.form'):
            shutil.copy(path, tmp/path.name)
        source = tmp/'ZzSharedMajor.form'
        source.write_text(SHARED_MAJOR)
        for b, verdict in ((binary, 'checked zz_fr_direct by term'), (bad, 'zz_fr_direct ' + BUDGET)):
            r = subprocess.run([b, '--check', source], text=True, capture_output=True, timeout=600)
            assert verdict in r.stdout + r.stderr, (b, verdict, r.stdout[-500:], r.stderr[-500:])
    print('PASS: a shared folded major stays folded under a common recursor head')


def symbolic_controls(binary):
    """Real walk and replay proofs fit the budget and detect changed inputs."""
    def check(module, names=(), mutant=None):
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
            for path in (ROOT/'FormLang').glob('*.form'):
                shutil.copy(path, tmp)
            if mutant:
                target, old, new, failed = mutant
                source = Path(tmp)/(target + '.form')
                text = source.read_text()
                assert text.count(old) == 1, (target, old)
                source.write_text(text.replace(old, new))
            r = subprocess.run([binary, '--check', Path(tmp)/(module + '.form')],
                               cwd=tmp, text=True, capture_output=True, timeout=120)
            if mutant:
                assert r.returncode != 0 and BUDGET not in r.stderr, r.stderr[-500:]
                error = f': declaration {failed} failed type checking'
                assert any(line.endswith(error) for line in r.stderr.splitlines()), r.stderr[-500:]
            else:
                assert r.returncode == 0, r.stderr[-500:]
                checked = set(r.stdout.splitlines())
                for name in names:
                    assert f'checked {name} by term' in checked, (name, r.stdout[-500:])

    check('X86Ex', ('walk_example_1g', 'walk_example_2m', 'walk_example_xd_pk', 'noptw_pt_native'))
    check('RamReplayMissQ', ('rfr_chk', 'rq_prefix', 'rq_chk'))
    # Clear the present bit in the first page-table entry.
    entry = 'def wxMem1g : X86Mem := fun (a : N) =>\n  pick N (neq a (wxPage (n1 nz))) ('
    check('X86Ex', mutant=('X86Ex', entry + 'n1', entry + 'n0', 'walk_example_1g'))
    check('RamReplayFresh', mutant=('RamReplayFresh', 'add rfr31 a', 'add rfr30 a', 'rfr_group'))
    table = 'def rqU : Table := klTParam '
    check('RamReplayMissQ', mutant=('RamReplayMissQ', table + 'kp3', table + 'kp0', 'rq_distinct'))
    print('PASS: native walk and symbolic replay proofs detect implementation mutations')


def nested_majors(binary):
    """mo_tab folds six nested natRec decisions (moAll) over closed bodies.
    Reducing each recursor major on a closed delta memo miss and then
    traversing the rebuilt spine again exhausted its budget (e5504c02)."""
    r = subprocess.run([binary, '--check', ROOT/'FormLang/MyersGates.form'],
                       text=True, capture_output=True, timeout=300)
    assert r.returncode == 0 and 'checked mo_tab by term' in r.stdout, r
    print('PASS: nested closed recursor majors (mo_tab) stay within budget')


def parametric_majors(binary):
    """Dual of nested_majors: traversing every branch before a closed
    parameterized major exhausted Build. A valid but non-ranked reserve
    cannot satisfy this goal. Also check the exact concrete score."""
    r = subprocess.run([binary, '--check', ROOT/'FormLang/DiagramSamples.form'],
                       text=True, capture_output=True, timeout=300)
    assert r.returncode == 0, r.stderr
    checked = set(r.stdout.splitlines())
    for name in ('d_retry_score', 'd_build_score', 'd_retry_search', 'd_build_search', 'd_proposals_bound'):
        assert f'checked {name} by term' in checked, (name, r.stdout[-500:])
    print('PASS: closed parametric recursors check ranked Build and Retry scores')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
