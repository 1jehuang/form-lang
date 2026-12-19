"""Native inductive types and `by decide`: acceptance and rejection cases."""
import os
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
]

REJECT = {
    'wrong iota': NAT + REC + '''def add : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x : Nat) (r : Nat) => succ r) n
def EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y
theorem bad : EqN (add (succ zero) (succ zero)) (succ zero)
  by term fun (P : Nat -> Prop) (h : P (add (succ zero) (succ zero))) => h
''',
    'negative': 'def W : Type := %type\ndef w : (W -> W) -> W := %ctor\n',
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
        # decide checks exactly the iota-true instances.
        r = check(native + 'theorem t : Holds (beq two two) by decide\n')
        assert r.returncode == 0, r
        r = check(native + 'theorem t : Holds (beq zero (succ zero)) by decide\n')
        assert r.returncode == 1, r
        r = check(native + 'theorem t : EqB ff tt by term fun (P : Bool2 -> Prop) (h : P ff) => h\n')
        assert r.returncode == 1, r
    print('native inductive: ok')


if __name__ == '__main__':
    main(*(Path(a) for a in sys.argv[1:]))
