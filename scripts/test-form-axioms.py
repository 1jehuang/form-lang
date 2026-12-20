"""Kernel axiom %propext, quotients %quot..%qsound and the derived funext:
statements, tracking, iota and refusals.

Every accepted declaration line is compared exactly, so the transitive
axiom report ("checked NAME by term axioms: ...") is part of the contract.
Mutants rebuild the kernel with one check removed and the guarded case
must flip."""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

PROPEXT = 'def propext : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P a -> P b := %propext\n'
EQ = 'def Eq : forall (A : Type), A -> A -> Prop := fun (A : Type) (x y : A) => forall (P : A -> Prop), P x -> P y\n'
def quot(sa, sb='Type', n=''):
    """Quot at A : sa lifting into sb, names suffixed by n."""
    return (f'def Quot{n} : forall (A : {sa}), (A -> A -> Prop) -> {sa} := %quot\n'
        f'def qmk{n} : forall (A : {sa}) (r : A -> A -> Prop), A -> Quot{n} A r := %qmk\n'
        f'def qlift{n} : forall (A : {sa}) (r : A -> A -> Prop) (B : {sb}) (f : A -> B), (forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) -> Quot{n} A r -> B := %qlift\n'
        f'def qind{n} : forall (A : {sa}) (r : A -> A -> Prop) (B : Quot{n} A r -> Prop), (forall (a : A), B (qmk{n} A r a)) -> forall (q : Quot{n} A r), B q := %qind\n'
        f'def qsound{n} : forall (A : {sa}) (r : A -> A -> Prop) (a b : A), r a b -> forall (P : Quot{n} A r -> Prop), P (qmk{n} A r a) -> P (qmk{n} A r b) := %qsound\n')
QNAMES = ['Quot by term', 'qmk by term', 'qlift by term', 'qind by term', 'qsound by term axioms: Quot.sound']


def funext_from(name, sa, sb, n=''):
    """funext for A : sa, B : A -> sb with Leibniz equality, from qsound."""
    F = '(forall (x : A), B x)'
    R = f'(fun (u v : {F}) => forall (x : A) (P : B x -> Prop), P (u x) -> P (v x))'
    return (f'theorem {name} : forall (A : {sa}) (B : A -> {sb}) (f g : {F}), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : {F} -> Prop), P f -> P g by term '
        f'fun (A : {sa}) (B : A -> {sb}) (f g : {F}) (h : forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) (P : {F} -> Prop) (pf : P f) => '
        f'qsound{n} {F} {R} f g h (fun (q : Quot{n} {F} {R}) => P (fun (x : A) => qlift{n} {F} {R} (B x) (fun (u : {F}) => u x) (fun (u v : {F}) (e : forall (x : A) (P : B x -> Prop), P (u x) -> P (v x)) => e x) q)) pf\n')


QUOT = quot('Type')
FUNEXT = EQ + QUOT + funext_from('funextL', 'Type', 'Type') + (
    'theorem funext : forall (A : Type) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A), Eq (B x) (f x) (g x)) -> Eq (forall (x : A), B x) f g by term funextL\n')
FUNEXT_LINES = ['Eq by term'] + QNAMES + ['funextL by term axioms: Quot.sound', 'funext by term axioms: Quot.sound']
TRUE = 'def True : Prop := forall (C : Prop), C -> C\ntheorem triv : True by term fun (C : Prop) (c : C) => c\n'
NAT = '''def Nat : Type := %type
def zero : Nat := %ctor
def succ : Nat -> Nat := %ctor
def natRec : forall (C : Nat -> Type), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec
def natInd : forall (C : Nat -> Prop), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec
def add : Nat -> Nat -> Nat := fun (m n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x r : Nat) => succ r) n
'''
# zero + n = n needs induction: the two functions are not convertible.
ZERO_ADD = '''theorem zero_add : forall (n : Nat), Eq Nat (add zero n) n by term
  natInd (fun (n : Nat) => Eq Nat (add zero n) n) (fun (P : Nat -> Prop) (h : P zero) => h)
    (fun (n : Nat) (ih : Eq Nat (add zero n) n) (P : Nat -> Prop) => ih (fun (m : Nat) => P (succ m)))
'''

ACCEPT = {
    'propext use': (PROPEXT + TRUE +
        'theorem pe : forall (P : Prop -> Prop), P True -> P (True -> True) by term '
        'propext True (True -> True) (fun (h : True) (x : True) => x) (fun (h : True -> True) => triv)\n'
        'theorem via : forall (P : Prop -> Prop), P True -> P (True -> True) by term pe\n',
        ['propext by term axioms: propext', 'True by term', 'triv by term',
         'pe by term axioms: propext', 'via by term axioms: propext']),
    # Lean's statement with Iff is a corollary of the curried one.
    'propext iff': (PROPEXT +
        'def And : Prop -> Prop -> Prop := fun (a b : Prop) => forall (C : Prop), (a -> b -> C) -> C\n'
        'def Iff : Prop -> Prop -> Prop := fun (a b : Prop) => And (a -> b) (b -> a)\n'
        'def EqP : Prop -> Prop -> Prop := fun (a b : Prop) => forall (P : Prop -> Prop), P a -> P b\n'
        'theorem propext_iff : forall (a b : Prop), Iff a b -> EqP a b by term fun (a b : Prop) (h : Iff a b) => '
        'h (EqP a b) (fun (x : a -> b) (y : b -> a) => propext a b x y)\n',
        ['propext by term axioms: propext', 'And by term', 'Iff by term', 'EqP by term',
         'propext_iff by term axioms: propext']),
    'funext add': (FUNEXT + NAT + ZERO_ADD +
        'theorem fe : Eq (Nat -> Nat) (add zero) (fun (n : Nat) => n) by term '
        'funext Nat (fun (x : Nat) => Nat) (add zero) (fun (n : Nat) => n) zero_add\n'
        'def Clean : Prop := forall (n : Nat), Eq Nat (add zero n) n\n',
        FUNEXT_LINES + ['Nat by term', 'zero by term',
         'succ by term', 'natRec by term', 'natInd by term', 'add by term',
         'zero_add by term', 'fe by term axioms: Quot.sound', 'Clean by term']),
    # A Prop domain (Pi tag 6), a Prop codomain (Quot at Prop) and Type1.
    'funext sorts': (TRUE + quot('Type') + funext_from('funextD', 'Type', 'Type')
        + funext_from('funextP', 'Prop', 'Type')
        + quot('Prop', 'Prop', '0') + funext_from('funextQ', 'Type', 'Prop', n='0')
        + quot('Type1', 'Type1', '1') + funext_from('funext1', 'Type1', 'Type1', n='1')
        + 'theorem mix : forall (A : Type) (P : (A -> True) -> Prop), P (fun (x : A) => triv) -> P (fun (x : A) => triv) by term '
        'fun (A : Type) => funextQ A (fun (x : A) => True) (fun (x : A) => triv) (fun (x : A) => triv) (fun (x : A) (Q : True -> Prop) (h : Q triv) => h)\n',
        ['True by term', 'triv by term'] + QNAMES + ['funextD by term axioms: Quot.sound', 'funextP by term axioms: Quot.sound']
        + [l.replace(' by', '0 by') for l in QNAMES] + ['funextQ by term axioms: Quot.sound']
        + [l.replace(' by', '1 by') for l in QNAMES] + ['funext1 by term axioms: Quot.sound', 'mix by term axioms: Quot.sound']),
    # Iota by conversion, and lift/ind without sound carry no axiom.
    'quot iota': (EQ + QUOT +
        'theorem iota : forall (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A), Eq B (qlift A r B f h (qmk A r a)) (f a) by term '
        'fun (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A) (P : B -> Prop) (p : P (f a)) => p\n'
        'def mk2 : forall (A : Type) (r : A -> A -> Prop), A -> Quot A r := qmk\n'
        'theorem iota_delta : forall (A : Type) (r : A -> A -> Prop) (B : Type) (b : B) (a : A), Eq B (qlift A r B (fun (x : A) => b) (fun (x y : A) (e : r x y) (P : B -> Prop) (p : P b) => p) (mk2 A r a)) b by term '
        'fun (A : Type) (r : A -> A -> Prop) (B : Type) (b : B) (a : A) (P : B -> Prop) (p : P b) => p\n'
        'theorem ind_clean : forall (A : Type) (r : A -> A -> Prop) (q : Quot A r), Eq (Quot A r) q q by term '
        'fun (A : Type) (r : A -> A -> Prop) => qind A r (fun (q : Quot A r) => Eq (Quot A r) q q) (fun (a : A) (P : Quot A r -> Prop) (p : P (qmk A r a)) => p)\n',
        ['Eq by term'] + QNAMES + ['iota by term', 'mk2 by term', 'iota_delta by term', 'ind_clean by term']),
}
ACCEPT['both axioms'] = (PROPEXT + FUNEXT + TRUE +
    'theorem two : forall (P : Prop -> Prop), P True -> P True by term fun (P : Prop -> Prop) => '
    'propext True True (fun (h : True) => h) (fun (h : True) => h) (fun (q : Prop) => P q -> P q) '
    '(funext Prop (fun (x : Prop) => Prop) (fun (x : Prop) => x) (fun (x : Prop) => x) '
    '(fun (x : Prop) (Q : Prop -> Prop) (h : Q x) => h) (fun (f : Prop -> Prop) => P True -> P True) (fun (h : P True) => h))\n',
    ['propext by term axioms: propext'] + FUNEXT_LINES +
    ['True by term', 'triv by term', 'two by term axioms: Quot.sound propext'])

REJECT = {
    # Malformed uses.
    'propext one direction': 'def bad : forall (a b : Prop), (a -> b) -> forall (P : Prop -> Prop), P a -> P b := %propext\n',
    'propext swapped': 'def bad : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P b -> P a -> P a := %propext\n',
    'propext at Type': 'def bad : forall (a b : Type), (a -> b) -> (b -> a) -> forall (P : Type -> Prop), P a -> P b := %propext\n',
    '%funext retired': 'def bad : Prop := %funext\n',
    'quot symbolic level': 'def Quot : forall (A : Sort{u}), (A -> A -> Prop) -> Sort{u} := %quot\n',
    'quot not a telescope': 'def bad : Prop := %quot\n',
    'quot wrong statement': 'def Quot : forall (A : Type), (A -> A -> Prop) -> Prop := %quot\n',
    'nested axiom': 'def bad : Prop -> Prop := fun (x : Prop) => %propext\n',
    'axiom as proof': 'theorem bad : forall (a : Prop), a -> a by term %propext\n',
    'axiom applied': PROPEXT.replace(':= %propext', ':= %propext %propext'),
    'misspelled': 'def bad : Prop := %propex\n',
    # No classical logic: neither token exists and no axiom statement
    # can be bent into excluded middle or choice.
    'em token': 'def em : forall (p : Prop), p := %em\n',
    'choice token': 'def c : forall (A : Type), A := %choice\n',
    'em via propext': 'def em : forall (p : Prop), (forall (C : Prop), (p -> C) -> ((p -> forall (Z : Prop), Z) -> C) -> C) := %propext\n',
    'em via qsound': QUOT.split('def qsound')[0] + 'def em : forall (p : Prop), (forall (C : Prop), (p -> C) -> ((p -> forall (Z : Prop), Z) -> C) -> C) := %qsound\n',
}
QSPLIT = QUOT.splitlines(keepends=True)
LIFT_T = 'forall (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B), '
REJECT.update({
    # Iota fires only on the paired mk: not on a variable major, not on
    # another constant of mk's type.
    'iota variable major': EQ + QUOT + 'theorem bad : forall (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A) (q : Quot A r), Eq B (qlift A r B f h q) (f a) by term '
        'fun (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A) (q : Quot A r) (P : B -> Prop) (p : P (f a)) => p\n',
    'iota other mk': EQ + QUOT + 'theorem bad : forall (m : forall (A : Type) (r : A -> A -> Prop), A -> Quot A r) (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A), Eq B (qlift A r B f h (m A r a)) (f a) by term '
        'fun (m : forall (A : Type) (r : A -> A -> Prop), A -> Quot A r) (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A) (P : B -> Prop) (p : P (f a)) => p\n',
    'iota other sort mk': EQ + QUOT + quot('Type1', 'Type', '1') + 'theorem bad : forall (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A), Eq B (qlift A r B f h (qmk1 A r a)) (f a) by term '
        'fun (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B) (h : forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) (a : A) (P : B -> Prop) (p : P (f a)) => p\n',
    # Order and uniqueness per sort.
    'second quot': QUOT + QSPLIT[0].replace('def Quot ', 'def Quot2 '),
    'second mk': QUOT + QSPLIT[1].replace('def qmk ', 'def qmk2 '),
    'mk before quot': QSPLIT[1].replace('Quot A r', 'Prop'),
    'lift before mk': QSPLIT[0] + QSPLIT[2],
    # The respect hypothesis is mandatory and exact.
    'lift without h': ''.join(QSPLIT[:2]) + 'def qlift : ' + LIFT_T + 'Quot A r -> B := %qlift\n',
    'lift h reversed': ''.join(QSPLIT[:2]) + 'def qlift : ' + LIFT_T + '(forall (a b : A), r a b -> forall (P : B -> Prop), P (f b) -> P (f a)) -> Quot A r -> B := %qlift\n',
    'lift h weak': ''.join(QSPLIT[:2]) + 'def qlift : ' + LIFT_T + '(forall (a b : A), r b a -> forall (P : B -> Prop), P (f a) -> P (f b)) -> Quot A r -> B := %qlift\n',
    'lift h trivial': ''.join(QSPLIT[:2]) + 'def qlift : ' + LIFT_T + '(forall (a b : A), r a b -> r a b) -> Quot A r -> B := %qlift\n',
    'sound swapped': ''.join(QSPLIT[:2]) + 'def qsound : forall (A : Type) (r : A -> A -> Prop) (a b : A), r b a -> forall (P : Quot A r -> Prop), P (qmk A r a) -> P (qmk A r b) := %qsound\n',
    # A quotient type that reads an axiom is refused, not silently cleared.
    'quot reads axiom': PROPEXT + 'def T0 : Type1 := (fun (e : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P a -> P b) => forall (A : Type), (A -> A -> Prop) -> Type) propext\n'
        'def Quot : T0 := %quot\n',
})
# With all five, the collapse of a two-point type through a total
# relation still needs a respecting h, which does not exist.
BOOL = 'def Bool : Type := %type\ndef tt : Bool := %ctor\ndef ff : Bool := %ctor\ndef boolRec : forall (C : Bool -> Type), C tt -> C ff -> forall (b : Bool), C b := %rec\n'
FALSE_TRY = ('def Tot : Bool -> Bool -> Prop := fun (a b : Bool) => forall (C : Prop), C -> C\n'
    'theorem bad : forall (Z : Prop), Z by term fun (Z : Prop) => '
    'qsound Bool Tot tt ff (fun (C : Prop) (c : C) => c) '
    '(fun (q : Quot Bool Tot) => boolRec (fun (b : Bool) => Prop) (forall (Y : Prop), Y -> Y) Z (qlift Bool Tot Bool (fun (b : Bool) => b) (fun (a b : Bool) (t : Tot a b) (P : Bool -> Prop) (p : P a) => p) q)) '
    '(fun (Y : Prop) (y : Y) => y)\n')
REJECT['false via quot'] = QUOT + BOOL + FALSE_TRY
# Even with both axioms, excluded middle does not check by the obvious terms.
EM = 'def Or : Prop -> Prop -> Prop := fun (a b : Prop) => forall (C : Prop), (a -> C) -> (b -> C) -> C\ndef Not : Prop -> Prop := fun (a : Prop) => a -> forall (Z : Prop), Z\n'
REJECT['em with axioms'] = PROPEXT + FUNEXT + EM + 'theorem em : forall (p : Prop), Or p (Not p) by term fun (p : Prop) (C : Prop) (l : p -> C) (r : Not p -> C) => r (fun (h : p) (Z : Prop) => propext p p (fun (x : p) => x) (fun (x : p) => x) (fun (q : Prop) => Z) h)\n'
# The motive of sound's conclusion must land in Prop, not Type.
REJECT['sound motive in Type'] = ''.join(QSPLIT[:2]) + 'def qsound : forall (A : Type) (r : A -> A -> Prop) (a b : A), r a b -> forall (P : Quot A r -> Type), P (qmk A r a) -> P (qmk A r b) := %qsound\n'


def run(binary, source, text):
    source.write_text(text)
    return subprocess.run([binary, '--check', source], text=True, capture_output=True, timeout=120)


def main(binary=ROOT/'form'):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        source = Path(tmp)/'Case.form'
        for name, (text, lines) in ACCEPT.items():
            r = run(binary, source, text)
            assert r.returncode == 0, (name, r.stdout, r.stderr)
            got = [l.removeprefix('checked ') for l in r.stdout.splitlines()]
            assert got == lines, (name, got)
        for name, text in REJECT.items():
            r = run(binary, source, text)
            assert r.returncode == 1, (name, r.stdout, r.stderr)
        # Existing files never report an axiom: Native.form is unchanged.
        r = run(binary, source, (ROOT/'FormLang'/'Native.form').read_text())
        assert r.returncode == 0 and 'axioms:' not in r.stdout, r
    print(f'form axioms: {len(ACCEPT)} accepted with exact reports, {len(REJECT)} rejected')
    mutants = [
        # Without the statement conversion any type is accepted as an axiom.
        ('no statement check', 'if [sp - 4] == [sp - 1] goto checked\n',
         'goto checked\n', REJECT['em via propext'], 0, None),
        # Without propagation on a global read the report loses `via`.
        ('no propagation', 'if q == 0 goto global_axioms_done\n[9974] = 1\n',
         'if q == 0 goto global_axioms_done\n', ACCEPT['propext use'][0], 0, 'via by term\n'),
        # Without quotient iota funext no longer checks.
        ('no quot iota', 'if [9986] != 0 goto quot_iota\n', '', FUNEXT, 1, None),
        # Without sound's own bit the report loses Quot.sound.
        ('no sound bit', 'axiom_own_two:\n[9975] = 1\n', 'axiom_own_two:\n', FUNEXT, 0, 'funext by term\n'),
    ]
    for name, old, new, case, expect, line in mutants:
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
            tmp = Path(tmp)
            shutil.copytree(ROOT/'bootstrap', tmp/'bootstrap')
            term = tmp/'bootstrap'/'term.form'
            text = term.read_text()
            assert text.count(old) == 1, ('mutation site not found', name)
            term.write_text(text.replace(old, new))
            bad = tmp/'mutant'
            r = subprocess.run([binary, '--rebuild', bad], cwd=tmp, text=True, capture_output=True, timeout=600)
            assert r.returncode == 0 and bad.exists(), (name, r)
            r = run(bad, tmp/'Case.form', case)
            assert r.returncode == expect, (name, r)
            if line:
                assert ('checked ' + line) in r.stdout, (name, r.stdout)
        print(f'form axioms mutant caught: {name}')


if __name__ == '__main__':
    main(*(Path(a) for a in sys.argv[1:]))
