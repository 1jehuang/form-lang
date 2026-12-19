"""Check expected-result inference through the normal Form proof path."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

PRELUDE = '''theorem keep (P : Prop) (h : P) : P := h
theorem point {P : Prop} (h : P) : P := h
def uid {A : Sort{u}} (x : A) : A := x
def left {A B : Type} (x : A) (y : B) : A := x
def repeat {X : Type} (A : Type) (x : X) : X := x
def ignore {A : Type} (X : Type) : Type := X
def Rel {A : Type} (x y : A) : Prop := forall (P : A -> Prop), P x -> P y
theorem rr {A : Type} {x : A} : Rel x x := fun (P : A -> Prop) (h : P x) => h
theorem accept (A : Type) (x : A) (e : Rel x x) : Rel x x := e
def Fn : Type := Prop -> Prop
def Fn2 : Type := Fn
def mk : Prop -> Fn2 := fun (P Q : Prop) => Q
'''

# Declaration, omitted arguments, and the exact elaboration expected on the wire.
CASES = [
    ('theorem again (P : Prop) : P -> P', 'keep _', 'keep P'),
    ('theorem script (P : Prop) : P -> P', 'by exact point', 'by exact @point P'),
    ('def closed : Prop -> Prop', 'uid.{1}', '@uid.{1} Prop'),
    ('def renamed : forall (A : Type), A -> A',
     'fun (X : Type) => @uid.{1} _', 'fun (X : Type) => @uid.{1} X'),
    ('theorem localCall (P : Prop) (k : forall (Q : Prop), Q -> Q) : P -> P', 'k _', 'k P'),
    ('def mixed (A B : Type) (x : A) : B -> A', 'left x', '@left A B x'),
    ('def lifted (C : Type) : forall (T : Type), C -> C', 'repeat', '@repeat C'),
    ('theorem indexed (A : Type) (x : A) : Rel x x', 'rr', '@rr A x'),
    ('theorem dependent (A : Type) (x : A) : Rel x x', 'accept A x rr', 'accept A x (@rr A x)'),
    ('theorem nested (P : Prop) : P -> P',
     'point (point (keep _))', '@point (P -> P) (@point (P -> P) (keep P))'),
    ('theorem siblings (P : Prop) (f : (P -> P) -> (P -> P) -> P -> P) : P -> P',
     'f (keep _) point', 'f (keep P) (@point P)'),
    ('theorem shadow (P : Prop) (f : (forall (R : Prop), P -> P) -> P -> P) : P -> P',
     'f (fun (P : Prop) => keep _)', 'f (fun (R : Prop) => keep P)'),
    # Evidence whose type reaches a product only through a chain of closed
    # aliases (orangutan, X86 Mem := N -> N), with no expected type at the hole.
    ('def aliased (P : Prop) : Prop',
     '(fun (h : Prop) => h) (uid.{1} (mk P P))',
     '(fun (h : Prop) => h) (@uid.{1} Prop (mk P P))'),
    ('theorem through (P Q : Prop) : Rel (mk P Q) (mk P Q)',
     '(fun (h : Rel (mk P Q) (mk P Q)) => h) (accept _ (mk P Q) (@rr Prop (mk P Q)))',
     '(fun (h : Rel (mk P Q) (mk P Q)) => h) (accept Prop (mk P Q) (@rr Prop (mk P Q)))'),
]


def main(binary=ROOT/'form'):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        source, output = Path(tmp)/'Inference.form', Path(tmp)/'frame'

        def frame(text, error=None):
            source.write_text(PRELUDE + text)
            output.write_bytes(b'prior')
            result = subprocess.run([binary, '--proof-frame', source, output],
                                    text=True, capture_output=True, timeout=30)
            data = output.read_bytes()
            if error:
                assert result.returncode == 1 and error in result.stderr, (text, result)
                assert data == b'prior', result
            else:
                assert result.returncode == 0 and data not in (b'', b'prior'), result
                return data

        inferred = ''.join(f'{decl} := {rhs}\n' for decl, rhs, _ in CASES)
        explicit = ''.join(f'{decl} := {rhs}\n' for decl, _, rhs in CASES)
        assert frame(explicit) == frame(inferred)
        subprocess.run([binary, '--check', source], check=True, capture_output=True, timeout=30)

        # The expected type cannot invent a proof, guess an unused parameter,
        # or move T (even inside an arrow) outside its matching product.
        for bad in ('def bad (A : Type) : A := _',
                    'theorem bad (P : Prop) : P -> P := keep _ _',
                    'def bad (A : Type) : Type := ignore A',
                    'def bad : forall (T : Type), T -> T := repeat',
                    'def bad : forall (T : Type), (T -> T) -> T -> T := repeat',
                    'def bad (f : (forall (T : Type), T -> T) -> Prop) : Prop := f repeat',
                    # Expected types do not yet flow through a beta-redex head.
                    'theorem bad (P Q : Prop) : Rel (mk P Q) (mk P Q) := '
                    '(fun (h : Rel (mk P Q) (mk P Q)) => h) (accept Prop (mk P Q) rr)'):
            frame(bad, 'cannot infer implicit argument')

        # Genuinely malformed terms keep the syntax error, aliases or not.
        for bad in ('theorem bad (P : Prop) : Prop -> Prop := (fun (h : Prop -> Prop) => h) (uid (mk P)))',
                    'theorem bad (P : Prop) : Prop := mk P (',
                    'theorem bad (P : Prop) : Prop := ( => P)'):
            frame(bad, 'invalid term syntax')

        # A first-order candidate is not a verdict. The kernel must reject
        # conflicting occurrences, including those in a nested argument.
        for bad in ('theorem bad (P Q : Prop) : P -> Q := keep _',
                    'theorem bad (A : Type) (x y : A) : Rel x y := rr',
                    'theorem bad (P Q : Prop) (f : (P -> Q) -> P) : P := f (keep _)',
                    'theorem bad (P Q : Prop) (h : P) : Q := point h'):
            frame(bad, 'bad failed type checking')
    print('PASS: expected result and nested argument inference, scope and kernel checks')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
