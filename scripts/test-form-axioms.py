"""Kernel axioms %propext and %funext: statements, tracking and refusals.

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
FUNEXT = EQ + 'def funext : forall (A : Type) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A), Eq (B x) (f x) (g x)) -> Eq (forall (x : A), B x) f g := %funext\n'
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
        ['Eq by term', 'funext by term axioms: funext', 'Nat by term', 'zero by term',
         'succ by term', 'natRec by term', 'natInd by term', 'add by term',
         'zero_add by term', 'fe by term axioms: funext', 'Clean by term']),
    # Dependent codomain, a Prop domain (Pi tag 6), a Prop codomain, Type1.
    'funext sorts': (TRUE +
        'def funextD : forall (A : Type) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Prop), P f -> P g := %funext\n'
        'def funextP : forall (A : Prop) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Prop), P f -> P g := %funext\n'
        'def funextQ : forall (A : Type) (B : A -> Prop) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Prop), P f -> P g := %funext\n'
        'def funext1 : forall (A : Type1) (B : A -> Type1) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Prop), P f -> P g := %funext\n'
        'theorem mix : forall (A : Type) (P : (A -> True) -> Prop), P (fun (x : A) => triv) -> P (fun (x : A) => triv) by term '
        'fun (A : Type) => funextQ A (fun (x : A) => True) (fun (x : A) => triv) (fun (x : A) => triv) (fun (x : A) (Q : True -> Prop) (h : Q triv) => h)\n',
        ['True by term', 'triv by term', 'funextD by term axioms: funext', 'funextP by term axioms: funext',
         'funextQ by term axioms: funext', 'funext1 by term axioms: funext', 'mix by term axioms: funext']),
}
ACCEPT['both axioms'] = (PROPEXT + FUNEXT + TRUE +
    'theorem two : forall (P : Prop -> Prop), P True -> P True by term fun (P : Prop -> Prop) => '
    'propext True True (fun (h : True) => h) (fun (h : True) => h) (fun (q : Prop) => P q -> P q) '
    '(funext Prop (fun (x : Prop) => Prop) (fun (x : Prop) => x) (fun (x : Prop) => x) '
    '(fun (x : Prop) (Q : Prop -> Prop) (h : Q x) => h) (fun (f : Prop -> Prop) => P True -> P True) (fun (h : P True) => h))\n',
    ['propext by term axioms: propext', 'Eq by term', 'funext by term axioms: funext',
     'True by term', 'triv by term', 'two by term axioms: funext propext'])

REJECT = {
    # Malformed uses.
    'propext one direction': 'def bad : forall (a b : Prop), (a -> b) -> forall (P : Prop -> Prop), P a -> P b := %propext\n',
    'propext swapped': 'def bad : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P b -> P a -> P a := %propext\n',
    'propext at Type': 'def bad : forall (a b : Type), (a -> b) -> (b -> a) -> forall (P : Type -> Prop), P a -> P b := %propext\n',
    'funext no hypothesis': EQ + 'def bad : forall (A : Type) (B : A -> Type) (f g : forall (x : A), B x), Eq (forall (x : A), B x) f g := %funext\n',
    'funext symbolic level': 'def bad : forall (A : Sort{u}) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Prop), P f -> P g := %funext\n',
    'funext not a telescope': 'def bad : Prop := %funext\n',
    'nested axiom': 'def bad : Prop -> Prop := fun (x : Prop) => %propext\n',
    'axiom as proof': 'theorem bad : forall (a : Prop), a -> a by term %propext\n',
    'axiom applied': PROPEXT.replace(':= %propext', ':= %propext %propext'),
    'misspelled': 'def bad : Prop := %propex\n',
    # No classical logic: neither token exists and no axiom statement
    # can be bent into excluded middle or choice.
    'em token': 'def em : forall (p : Prop), p := %em\n',
    'choice token': 'def c : forall (A : Type), A := %choice\n',
    'em via propext': 'def em : forall (p : Prop), (forall (C : Prop), (p -> C) -> ((p -> forall (Z : Prop), Z) -> C) -> C) := %propext\n',
    'em via funext': 'def em : forall (p : Prop), (forall (C : Prop), (p -> C) -> ((p -> forall (Z : Prop), Z) -> C) -> C) := %funext\n',
}
# Even with both axioms, excluded middle does not check by the obvious terms.
EM = 'def Or : Prop -> Prop -> Prop := fun (a b : Prop) => forall (C : Prop), (a -> C) -> (b -> C) -> C\ndef Not : Prop -> Prop := fun (a : Prop) => a -> forall (Z : Prop), Z\n'
REJECT['em with axioms'] = PROPEXT + FUNEXT + EM + 'theorem em : forall (p : Prop), Or p (Not p) by term fun (p : Prop) (C : Prop) (l : p -> C) (r : Not p -> C) => r (fun (h : p) (Z : Prop) => propext p p (fun (x : p) => x) (fun (x : p) => x) (fun (q : Prop) => Z) h)\n'
# The motive of the conclusion must land in Prop, not Type.
REJECT['funext sorts differ'] = 'def bad : forall (A : Type) (B : A -> Type) (f g : forall (x : A), B x), (forall (x : A) (P : B x -> Prop), P (f x) -> P (g x)) -> forall (P : (forall (x : A), B x) -> Type), P f -> P g := %funext\n'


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
