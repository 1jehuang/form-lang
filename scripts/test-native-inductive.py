"""Native inductive types and `by decide`: acceptance and rejection cases."""
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

NAT = '''def Nat : Type := %type
def zero : Nat := %ctor
def succ : Nat -> Nat := %ctor
'''
REC = 'def natRec : forall (C : Nat -> Type), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec\n'

ACCEPT = [
    NAT + REC + '''def add : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x : Nat) (r : Nat) => succ r) n
def EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y
theorem two : EqN (add (succ zero) (succ zero)) (succ (succ zero))
  by term fun (P : Nat -> Prop) (h : P (add (succ zero) (succ zero))) => h
''',
    NAT + 'def Alias : Type := Nat\ndef B : Type := %type\ndef b : Alias -> B := %ctor\n',
]

# Parametric families: uniform closed (A : Type) parameters, n <= 8.
LIST = NAT + REC + '''def EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y
def List : Type -> Type := %type
def nil : forall (A : Type), List A := %ctor
def cons : forall (A : Type), A -> List A -> List A := %ctor
'''
LISTREC = 'def listRec : forall (A : Type) (C : List A -> Type), C (nil A) -> (forall (x : A) (xs : List A), C xs -> C (cons A x xs)) -> forall (l : List A), C l := %rec\n'
LEN = LIST + LISTREC + '''def len : forall (A : Type), List A -> Nat := fun (A : Type) (l : List A) => listRec A (fun (l : List A) => Nat) zero (fun (x : A) (xs : List A) (r : Nat) => succ r) l
'''
PROD = NAT + '''def EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y
def Prod : Type -> Type -> Type := %type
def pair : forall (A : Type) (B : Type), A -> B -> Prod A B := %ctor
def prodRec : forall (A : Type) (B : Type) (C : Prod A B -> Type), (forall (a : A) (b : B), C (pair A B a b)) -> forall (p : Prod A B), C p := %rec
def snd : forall (A : Type) (B : Type), Prod A B -> B := fun (A : Type) (B : Type) (p : Prod A B) => prodRec A B (fun (p : Prod A B) => B) (fun (a : A) (b : B) => b) p
'''
TWO = 'cons Nat zero (cons Nat zero (nil Nat))'
PARAMETRIC_ACCEPT = {
    'list length': LEN + f'theorem t : EqN (len Nat ({TWO})) (succ (succ zero)) by term fun (P : Nat -> Prop) (h : P (len Nat ({TWO}))) => h\n',
    'prod snd': PROD + 'theorem t : EqN (snd Nat Nat (pair Nat Nat zero (succ zero))) (succ zero) by term fun (P : Nat -> Prop) (h : P (snd Nat Nat (pair Nat Nat zero (succ zero)))) => h\n',
    'eight parameters': 'def P8 : ' + 'Type -> ' * 8 + 'Type := %type\n',
    # A closed field written through an alias is checked after normalization.
    'aliased closed field': NAT + 'def Ty : Type := Nat\ndef L : Type -> Type := %type\ndef n : forall (A : Type), Ty -> L A := %ctor\n',
    'prop motive': LIST + 'def listInd : forall (A : Type) (C : List A -> Prop), C (nil A) -> (forall (x : A) (xs : List A), C xs -> C (cons A x xs)) -> forall (l : List A), C l := %rec\n',
}
PARAMETRIC_REJECT = {
    'list wrong iota': LEN + f'theorem t : EqN (len Nat ({TWO})) (succ zero) by term fun (P : Nat -> Prop) (h : P (len Nat ({TWO}))) => h\n',
    'prod wrong iota': PROD + 'theorem t : EqN (snd Nat Nat (pair Nat Nat zero (succ zero))) zero by term fun (P : Nat -> Prop) (h : P (snd Nat Nat (pair Nat Nat zero (succ zero)))) => h\n',
    'nine parameters': 'def P9 : ' + 'Type -> ' * 9 + 'Type := %type\n',
    'dependent parameter': 'def D : forall (A : Type), A -> Type := %type\n',
    'large field': 'def L : Type -> Type := %type\ndef n : forall (A : Type), Type -> L A := %ctor\n',
    'large function field': LIST + 'def L : Type -> Type := %type\ndef n : forall (A : Type), (Nat -> Prop) -> L A := %ctor\n',
    'parameter domain differs': LIST + 'def bad : forall (A : Prop), List Nat := %ctor\n',
    'index result': LIST + 'def bad : forall (A : Type), List Nat := %ctor\n',
    'swapped parameters': PROD.split('def pair')[0] + 'def pair : forall (A : Type) (B : Type), A -> B -> Prod B A := %ctor\n',
    'missing parameter': LIST + 'def bad : List Nat := %ctor\n',
    'field uses field': 'def L : Type -> Type := %type\ndef c : forall (A : Type) (X : Type), X -> L A := %ctor\n',
    'nested family': LIST + 'def bad : forall (A : Type), List (List A) -> List A := %ctor\n',
    'other instance': LIST + 'def bad : forall (A : Type), List Nat -> List A := %ctor\n',
    'negative parameter field': LIST + 'def bad : forall (A : Type), (List A -> A) -> List A := %ctor\n',
    'recursor parameter count': LIST + 'def r : forall (C : List Nat -> Type), C (nil Nat) -> forall (l : List Nat), C l := %rec\n',
    'recursor wrong minor': LIST + 'def r : forall (A : Type) (C : List A -> Type), C (nil A) -> (forall (x : A) (xs : List A), C (cons A x xs)) -> forall (l : List A), C l := %rec\n',
}

REJECT = {
    'wrong iota': NAT + REC + '''def add : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x : Nat) (r : Nat) => succ r) n
def EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y
theorem bad : EqN (add (succ zero) (succ zero)) (succ zero)
  by term fun (P : Nat -> Prop) (h : P (add (succ zero) (succ zero))) => h
''',
    'negative': 'def W : Type := %type\ndef w : (W -> W) -> W := %ctor\n',
    # A folded alias must not hide a negative occurrence (head-only force
    # in e2ec3ea2 accepted this until native types used the full normal form).
    'negative alias': 'def W : Type := %type\ndef Neg : Type := W -> W\ndef w : Neg -> W := %ctor\n',
    'negative alias chain': 'def W : Type := %type\ndef N1 : Type := W -> W\ndef N2 : Type := N1\ndef w : N2 -> W := %ctor\n',
    'negative alias in codomain': NAT + 'def W : Type := %type\ndef Neg : Type := W -> W\ndef w : (Nat -> Neg) -> W := %ctor\n',
    'negative alias in argument': 'def W : Type := %type\ndef Id : Type -> Type := fun (A : Type) => A\ndef w : Id (W -> W) -> W := %ctor\n',
    'nested negative': 'def W : Type := %type\ndef w : ((W -> Prop) -> W) -> W := %ctor\n',
    'prop family': 'def W : Prop := %type\n',
    'dependent ctor': 'def W : Type := %type\ndef w : forall (A : Type), A -> W := %ctor\n',
    'wrong result': NAT + 'def bad : Nat -> Prop := %ctor\n',
    'wrong recursor': NAT + 'def natRec : forall (C : Nat -> Type), C zero -> forall (n : Nat), C n := %rec\n',
    'swapped minors': NAT + 'def natRec : forall (C : Nat -> Type), (forall (n : Nat), C n -> C (succ n)) -> C zero -> forall (n : Nat), C n := %rec\n',
    'late ctor': NAT + REC + 'def again : Nat := %ctor\n',
    'nested rec': NAT + 'def r : Nat -> Nat := fun (x : Nat) => %rec\n',
}


def main(binary=ROOT/'form'):
    native = (ROOT/'FormLang'/'Native.form').read_text()
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        source = Path(tmp)/'Case.form'

        def check(text):
            source.write_text(text)
            return subprocess.run([binary, '--check', source], text=True,
                                  capture_output=True, timeout=60)

        for text in ACCEPT:
            r = check(text)
            assert r.returncode == 0, (text, r)
        for name, text in REJECT.items():
            r = check(text)
            assert r.returncode == 1, (name, r)
        for name, text in PARAMETRIC_ACCEPT.items():
            r = check(text)
            assert r.returncode == 0, (name, r)
        for name, text in PARAMETRIC_REJECT.items():
            r = check(text)
            assert r.returncode == 1, (name, r)
        # Far more than the old 32-family cap: 1248 families with one
        # constructor each plus Nat (3 rows) fill all 2499 rows and still check.
        many = ''.join(f'def T{i} : Type := %type\ndef c{i} : T{i} := %ctor\n'
                       for i in range(1248))
        r = check(many + NAT + REC + 'def one : Nat := succ zero\n')
        assert r.returncode == 0, r.stderr[-400:]
        # One more row overflows with a distinct message naming the culprit.
        r = check(many + NAT + REC + 'def T : Type := %type\ndef c : T := %ctor\n')
        assert r.returncode == 1, r
        assert r.stderr.strip() == ('declaration T failed: too many inductive types '
                                    '(at most 2499 native types and constructors)'), r.stderr
        # decide checks exactly the iota-true instances.
        r = check(native + 'theorem t : Holds (beq two two) by decide\n')
        assert r.returncode == 0, r
        r = check(native + 'theorem t : Holds (beq zero (succ zero)) by decide\n')
        assert r.returncode == 1, r
        r = check(native + 'theorem t : EqB ff tt by term fun (P : Bool2 -> Prop) (h : P ff) => h\n')
        assert r.returncode == 1, r
        # More than the old 32-family cap, each with a constructor and recursor.
        many = ''.join(f'def T{i} : Type := %type\ndef c{i} : T{i} := %ctor\n'
                       f'def r{i} : forall (C : T{i} -> Type), C c{i} -> forall (x : T{i}), C x := %rec\n'
                       for i in range(100))
        r = check(many)
        assert r.returncode == 0, r
        # The shared row pool holds exactly 2499 types and constructors.
        full = ''.join(f'def T{i} : Type := %type\n' for i in range(2499))
        r = check(full)
        assert r.returncode == 0, r
        r = check(full + 'def T2499 : Type := %type\n')
        assert r.returncode == 1, r
        assert r.stderr.strip() == ('declaration T2499 failed: too many inductive types '
                                    '(at most 2499 native types and constructors)'), r
        r = check(''.join(f'def T{i} : Type := %type\n' for i in range(2498)) + 'def c : T2497 := %ctor\ndef d : T2497 := %ctor\n')
        assert r.returncode == 1 and 'declaration d failed: too many inductive types' in r.stderr, r
    print('native inductive: ok')
    # Mutants: each weakens one check, and the case it guards must flip.
    mutants = [
        ('head-only force', 'p = sp - 2\n[9930] = p\nnode = [p]\ngoto force_nf\nnative_ready:\n',
         'p = sp - 2\ngoto force\nnative_ready:\n', REJECT['negative alias'], 0),
        ('no field smallness', 'if [9950] == 0 goto constructor_small\n',
         'goto constructor_small\n', PARAMETRIC_REJECT['large field'], 0),
        ('any parameter order', 'if [b + 1] != sub goto family_done\n', '',
         PARAMETRIC_REJECT['swapped parameters'], 0),
        ('iota misses recursive fields', 'cut = sub\nq = [p + 3]\ncut = cut + [q + 2]\n',
         'cut = sub\n', PARAMETRIC_ACCEPT['list length'], 1),
    ]
    for name, old, new, case, expect in mutants:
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
            source = tmp/'Case.form'
            source.write_text(case)
            r = subprocess.run([bad, '--check', source], text=True, capture_output=True, timeout=60)
            assert r.returncode == expect, (name, r)
        print(f'native inductive mutant caught: {name}')


if __name__ == '__main__':
    main(*(Path(a) for a in sys.argv[1:]))
