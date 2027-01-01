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

# Raised families have exactly one small parameter and no indices. The
# library proves eta by induction, not by a kernel conversion rule.
LIFT = (ROOT/'FormLang'/'ULift.form').read_text()
LARGE = NAT + LIFT
SMALL = LARGE + 'def Small : Type -> Type := %type\n'
PARAMETRIC_ACCEPT.update({
    'lift round trips': LARGE + '''def n : Nat := uLower Nat (uLift Nat zero)
theorem beta (P : Nat -> Prop) (h : P n) : P zero := h
''',
    'lift large motive': LIFT + '''def liftHigh : forall (A : Type) (C : ULift A -> Type1),
  (forall (x : A), C (uLift A x)) -> forall (r : ULift A), C r := %rec
def echo (A : Type) : ULift A -> ULift A := liftHigh A (fun (r : ULift A) => ULift A) (uLift A)
theorem beta (A : Type) (x : A) (P : ULift A -> Prop) (h : P (echo A (uLift A x))) : P (uLift A x) := h
''',
    'raised recursive iota': PARAMETRIC_ACCEPT['list length'].replace('List : Type -> Type :=',
                                                                     'List : Type -> Type1 :='),
})
PARAMETRIC_REJECT.update({
    'raised unparameterized': 'def U : Type1 := %type\n',
    'raised higher': 'def U : Type -> Type2 := %type\n',
    'raised many': 'def U : Type -> Type -> Type1 := %type\n',
    'raised indexed': NAT + 'def U : Type -> Nat -> Type1 := %type\n',
    'no implicit lift': LARGE + 'def bad : Type1 := Nat\n',
    'no implicit lower': LARGE + 'def bad : Type := ULift Nat\n',
    'raised field': SMALL + 'def bad : forall (A : Type), ULift Nat -> Small A := %ctor\n',
    'raised alias': SMALL + 'def U : Type1 := ULift Nat\ndef bad : forall (A : Type), U -> Small A := %ctor\n',
    'raised arrow': SMALL + 'def bad : forall (A : Type), (ULift Nat -> Nat) -> Small A := %ctor\n',
    'raised negative alias': NAT + '''def F : Prop := forall (P : Prop), P
def R : Type -> Type1 := %type
def Neg : Prop := R Nat -> F
def bad : forall (A : Type), Neg -> R A := %ctor
''',
    'raised late constructor': LIFT + 'def bad : forall (A : Type), ULift A := %ctor\n',
    'raised wrong iota': LARGE + 'theorem bad (P : Nat -> Prop) (h : P (uLower Nat (uLift Nat zero))) : P (succ zero) := h\n',
    'no implicit eta': LIFT + 'theorem bad (A : Type) (x : ULift A) (P : ULift A -> Prop) (h : P (uLift A (uLower A x))) : P x := h\n',
})

# Indexed families (docs/FORM-KERNEL.md#indexed-families): n <= 8 Type
# parameters, then m <= 4 first-order indices. Stuck-major cases fix the
# induction hypothesis's instantiated indices exactly.
IBASE = 'def Nat : Type := %type\ndef zero : Nat := %ctor\ndef succ : Nat -> Nat := %ctor\ndef natRec : forall (C : Nat -> Type), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec\ndef add : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x : Nat) (r : Nat) => succ r) n\ndef EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y\n'
VEC = IBASE + 'def Vec : Type -> Nat -> Type := %type\ndef vnil : forall (A : Type), Vec A zero := %ctor\ndef vcons : forall (A : Type) (n : Nat), A -> Vec A n -> Vec A (succ n) := %ctor\ndef vecRec : forall (A : Type) (C : forall (n : Nat), Vec A n -> Type), C zero (vnil A) -> (forall (n : Nat) (x : A) (xs : Vec A n), C n xs -> C (succ n) (vcons A n x xs)) -> forall (n : Nat) (v : Vec A n), C n v := %rec\n'
FIN = IBASE + 'def Fin : Nat -> Type := %type\ndef fz : forall (n : Nat), Fin (succ n) := %ctor\ndef fs : forall (n : Nat), Fin n -> Fin (succ n) := %ctor\ndef finRec : forall (C : forall (n : Nat), Fin n -> Type), (forall (n : Nat), C (succ n) (fz n)) -> (forall (n : Nat) (i : Fin n), C n i -> C (succ n) (fs n i)) -> forall (n : Nat) (i : Fin n), C n i := %rec\n'
INDEXED_ACCEPT = {
    'vec fin eqt by iota': 'def Nat : Type := %type\ndef zero : Nat := %ctor\ndef succ : Nat -> Nat := %ctor\ndef natRec : forall (C : Nat -> Type), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec\ndef add : Nat -> Nat -> Nat := fun (m : Nat) (n : Nat) => natRec (fun (x : Nat) => Nat) m (fun (x : Nat) (r : Nat) => succ r) n\ndef EqN : Nat -> Nat -> Prop := fun (x : Nat) (y : Nat) => forall (P : Nat -> Prop), P x -> P y\ndef Vec : Type -> Nat -> Type := %type\ndef vnil : forall (A : Type), Vec A zero := %ctor\ndef vcons : forall (A : Type) (n : Nat), A -> Vec A n -> Vec A (succ n) := %ctor\ndef vecRec : forall (A : Type) (C : forall (n : Nat), Vec A n -> Type), C zero (vnil A) -> (forall (n : Nat) (x : A) (xs : Vec A n), C n xs -> C (succ n) (vcons A n x xs)) -> forall (n : Nat) (v : Vec A n), C n v := %rec\ndef vsum : forall (n : Nat), Vec Nat n -> Nat := fun (n : Nat) (v : Vec Nat n) => vecRec Nat (fun (n : Nat) (v : Vec Nat n) => Nat) zero (fun (n : Nat) (x : Nat) (xs : Vec Nat n) (r : Nat) => add x r) n v\ndef v2 : Vec Nat (succ (succ zero)) := vcons Nat (succ zero) (succ zero) (vcons Nat zero (succ (succ zero)) (vnil Nat))\ntheorem vsum3 : EqN (vsum (succ (succ zero)) v2) (succ (succ (succ zero)))\n  by term fun (P : Nat -> Prop) (h : P (vsum (succ (succ zero)) v2)) => h\ndef Fin : Nat -> Type := %type\ndef fz : forall (n : Nat), Fin (succ n) := %ctor\ndef fs : forall (n : Nat), Fin n -> Fin (succ n) := %ctor\ndef finRec : forall (C : forall (n : Nat), Fin n -> Type), (forall (n : Nat), C (succ n) (fz n)) -> (forall (n : Nat) (i : Fin n), C n i -> C (succ n) (fs n i)) -> forall (n : Nat) (i : Fin n), C n i := %rec\ndef fval : forall (n : Nat), Fin n -> Nat := fun (n : Nat) (i : Fin n) => finRec (fun (n : Nat) (i : Fin n) => Nat) (fun (n : Nat) => zero) (fun (n : Nat) (i : Fin n) (r : Nat) => succ r) n i\ntheorem fval2 : EqN (fval (succ (succ (succ zero))) (fs (succ (succ zero)) (fs (succ zero) (fz zero)))) (succ (succ zero))\n  by term fun (P : Nat -> Prop) (h : P (succ (succ zero))) => h\ndef EqT : forall (A : Type), A -> A -> Type := %type\ndef trefl : forall (A : Type) (x : A), EqT A x x := %ctor\ndef eqtRec : forall (A : Type) (C : forall (a : A) (b : A), EqT A a b -> Type), (forall (x : A), C x x (trefl A x)) -> forall (a : A) (b : A) (e : EqT A a b), C a b e := %rec\ndef tsymm : forall (A : Type) (a : A) (b : A), EqT A a b -> EqT A b a := fun (A : Type) (a : A) (b : A) (e : EqT A a b) => eqtRec A (fun (a : A) (b : A) (e : EqT A a b) => EqT A b a) (fun (x : A) => trefl A x) a b e\ntheorem tsymm_refl : forall (P : EqT Nat zero zero -> Prop), P (trefl Nat zero) -> P (tsymm Nat zero zero (trefl Nat zero))\n  by term fun (P : EqT Nat zero zero -> Prop) (h : P (trefl Nat zero)) => h\n',
    'vec stuck iota': VEC + 'def vmap : forall (n : Nat), Vec Nat n -> Vec Nat n := fun (n : Nat) (v : Vec Nat n) => vecRec Nat (fun (n : Nat) (v : Vec Nat n) => Vec Nat n) (vnil Nat) (fun (n : Nat) (x : Nat) (xs : Vec Nat n) (r : Vec Nat n) => vcons Nat n (succ x) r) n v\ntheorem vmap1 : forall (P : Vec Nat (succ zero) -> Prop), P (vmap (succ zero) (vcons Nat zero zero (vnil Nat))) -> P (vcons Nat zero (succ zero) (vnil Nat))\n  by term fun (P : Vec Nat (succ zero) -> Prop) (h : P (vmap (succ zero) (vcons Nat zero zero (vnil Nat)))) => h\ndef VC : forall (n : Nat), Vec Nat n -> Type := fun (n : Nat) (v : Vec Nat n) => Nat\ntheorem vstep : forall (n : Nat) (x : Nat) (xs : Vec Nat n) (z : Nat) (s : forall (n : Nat) (x : Nat) (xs : Vec Nat n), Nat -> Nat) (P : Nat -> Prop), P (vecRec Nat VC z s (succ n) (vcons Nat n x xs)) -> P (s n x xs (vecRec Nat VC z s n xs))\n  by term fun (n : Nat) (x : Nat) (xs : Vec Nat n) (z : Nat) (s : forall (n : Nat) (x : Nat) (xs : Vec Nat n), Nat -> Nat) (P : Nat -> Prop) (h : P (vecRec Nat VC z s (succ n) (vcons Nat n x xs))) => h\n',
    'fin stuck iota': FIN + 'def FC : forall (n : Nat), Fin n -> Type := fun (n : Nat) (i : Fin n) => Nat\ntheorem fstep : forall (n : Nat) (i : Fin n) (z : forall (n : Nat), Nat) (s : forall (n : Nat) (i : Fin n), Nat -> Nat) (P : Nat -> Prop), P (finRec FC z s (succ n) (fs n i)) -> P (s n i (finRec FC z s n i))\n  by term fun (n : Nat) (i : Fin n) (z : forall (n : Nat), Nat) (s : forall (n : Nat) (i : Fin n), Nat -> Nat) (P : Nat -> Prop) (h : P (finRec FC z s (succ n) (fs n i))) => h\n',
    'two indices and walk': IBASE + 'def Le : Nat -> Nat -> Type := %type\ndef lrefl : forall (n : Nat), Le n n := %ctor\ndef lstep : forall (n : Nat) (m : Nat), Le n m -> Le n (succ m) := %ctor\ndef leRec : forall (C : forall (a : Nat) (b : Nat), Le a b -> Type), (forall (n : Nat), C n n (lrefl n)) -> (forall (n : Nat) (m : Nat) (h : Le n m), C n m h -> C n (succ m) (lstep n m h)) -> forall (a : Nat) (b : Nat) (h : Le a b), C a b h := %rec\ndef LC : forall (a : Nat) (b : Nat), Le a b -> Type := fun (a : Nat) (b : Nat) (h : Le a b) => Nat\ntheorem lsteq : forall (n : Nat) (m : Nat) (h : Le n m) (r : forall (n : Nat), Nat) (s : forall (n : Nat) (m : Nat) (h : Le n m), Nat -> Nat) (P : Nat -> Prop), P (leRec LC r s n (succ m) (lstep n m h)) -> P (s n m h (leRec LC r s n m h))\n  by term fun (n : Nat) (m : Nat) (h : Le n m) (r : forall (n : Nat), Nat) (s : forall (n : Nat) (m : Nat) (h : Le n m), Nat -> Nat) (P : Nat -> Prop) (q : P (leRec LC r s n (succ m) (lstep n m h))) => q\ndef Walk : forall (A : Type), A -> A -> Type := %type\ndef wnil : forall (A : Type) (x : A), Walk A x x := %ctor\ndef wstep : forall (A : Type) (x : A) (y : A) (z : A), Walk A y z -> Walk A x z := %ctor\ndef walkRec : forall (A : Type) (C : forall (a : A) (b : A), Walk A a b -> Type), (forall (x : A), C x x (wnil A x)) -> (forall (x : A) (y : A) (z : A) (w : Walk A y z), C y z w -> C x z (wstep A x y z w)) -> forall (a : A) (b : A) (w : Walk A a b), C a b w := %rec\ndef WC : forall (a : Nat) (b : Nat), Walk Nat a b -> Type := fun (a : Nat) (b : Nat) (w : Walk Nat a b) => Nat\ntheorem wsteq : forall (x : Nat) (y : Nat) (z : Nat) (w : Walk Nat y z) (r : forall (x : Nat), Nat) (s : forall (x : Nat) (y : Nat) (z : Nat) (w : Walk Nat y z), Nat -> Nat) (P : Nat -> Prop), P (walkRec Nat WC r s x z (wstep Nat x y z w)) -> P (s x y z w (walkRec Nat WC r s y z w))\n  by term fun (x : Nat) (y : Nat) (z : Nat) (w : Walk Nat y z) (r : forall (x : Nat), Nat) (s : forall (x : Nat) (y : Nat) (z : Nat) (w : Walk Nat y z), Nat -> Nat) (P : Nat -> Prop) (q : P (walkRec Nat WC r s x z (wstep Nat x y z w))) => q\ndef wlen : forall (a : Nat) (b : Nat), Walk Nat a b -> Nat := fun (a : Nat) (b : Nat) (w : Walk Nat a b) => walkRec Nat WC (fun (x : Nat) => zero) (fun (x : Nat) (y : Nat) (z : Nat) (w : Walk Nat y z) (r : Nat) => succ r) a b w\ndef w2 : Walk Nat zero zero := wstep Nat zero (succ zero) zero (wstep Nat (succ zero) zero zero (wnil Nat zero))\ntheorem wlen2 : EqN (wlen zero zero w2) (succ (succ zero))\n  by term fun (P : Nat -> Prop) (h : P (wlen zero zero w2)) => h\n',
    'index over parameter': 'def D : forall (A : Type), A -> Type := %type\n',
    'four indices': IBASE + 'def F4 : Nat -> Nat -> Nat -> Nat -> Type := %type\n',
}
FSTEP = INDEXED_ACCEPT['fin stuck iota']
INDEXED_REJECT = {
    'fin stuck wrong index': FSTEP.replace('P (s n i (finRec FC z s n i))', 'P (s n i (finRec FC z s (succ n) i))'),
    'vec wrong iota': INDEXED_ACCEPT['vec fin eqt by iota'].replace('(succ (succ (succ zero)))\n  by term fun (P : Nat -> Prop) (h : P (vsum', '(succ (succ zero))\n  by term fun (P : Nat -> Prop) (h : P (vsum'),
    'five indices': IBASE + 'def F5 : Nat -> Nat -> Nat -> Nat -> Nat -> Type := %type\n',
    'sort index': 'def S : Prop -> Type := %type\n',
    'proof index': 'def T : Prop := forall (P : Prop), P -> P\ndef S : T -> Type := %type\n',
    'open higher-order index domain': 'def S : forall (A : Type), (A -> A) -> Type := %type\n',
    'lambda index': IBASE + 'def S : (Nat -> Nat) -> Type := %type\ndef c : S (fun (x : Nat) => x) := %ctor\n',
    'wrong result parameter': IBASE + 'def V : Type -> Nat -> Type := %type\ndef c : forall (A : Type), V Nat zero := %ctor\n',
    'recursive field other parameter': IBASE + 'def V : Type -> Nat -> Type := %type\ndef c : forall (A : Type) (n : Nat), V Nat n -> V A (succ n) := %ctor\n',
    'negative indexed': FIN.split('def fz')[0] + 'def bad : forall (n : Nat), (Fin n -> Nat) -> Fin (succ n) := %ctor\n',
    'field uses field': IBASE + 'def Fin : Nat -> Type := %type\ndef fz : forall (n : Nat), Fin (succ n) := %ctor\ndef G : Type := %type\ndef g : forall (n : Nat), Fin n -> G := %ctor\n',
    'recursor index count': FIN.split('def finRec')[0] + 'def finRec : forall (C : Fin zero -> Type), forall (i : Fin zero), C i := %rec\n',
    'recursor wrong hypothesis index': FIN.split('def finRec')[0] + 'def finRec : forall (C : forall (n : Nat), Fin n -> Type), (forall (n : Nat), C (succ n) (fz n)) -> (forall (n : Nat) (i : Fin n), C (succ n) i -> C (succ n) (fs n i)) -> forall (n : Nat) (i : Fin n), C n i := %rec\n',
    'recursor wrong target index': FIN.split('def finRec')[0] + 'def finRec : forall (C : forall (n : Nat), Fin n -> Type), (forall (n : Nat), C n (fz n)) -> (forall (n : Nat) (i : Fin n), C n i -> C (succ n) (fs n i)) -> forall (n : Nat) (i : Fin n), C n i := %rec\n',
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

        docs = (ROOT/'docs'/'FORM-KERNEL.md').read_text()
        for family in ('Nat', 'List'):
            marker = f'<!-- native-example:{family} -->\n```form\n'
            assert docs.count(marker) == 1, family
            example, end, _ = docs.split(marker)[1].partition('\n```')
            assert end and ':= %rec' in example, family
            r = check(example + '\n')
            assert r.returncode == 0, (family, r)

        # Change only the second family marker, with a family already open.
        families = NAT + 'def Even : Nat -> Type := %type\ndef Odd : Nat -> Type := %type\n'
        r = check(families)
        assert r.returncode == 0, r
        r = check(families.removesuffix('%type\n') + '%mtype\n')
        assert r.returncode == 1 and 'invalid term syntax' in r.stderr, r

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
        for name, text in INDEXED_ACCEPT.items():
            r = check(text)
            assert r.returncode == 0, (name, r)
        for name, text in INDEXED_REJECT.items():
            r = check(text)
            assert r.returncode == 1, (name, r)
        # --eval reduces indexed recursors too (untrusted evaluator).
        source.write_text(INDEXED_ACCEPT['two indices and walk'] + 'def l2 : Nat := wlen zero zero w2\n')
        r = subprocess.run([binary, '--eval', source, 'l2'], text=True, capture_output=True, timeout=60)
        assert r.returncode == 0 and r.stdout.strip() == '(succ (succ zero))', r
        # Far more than the old 32-family cap: 1248 families with one
        # constructor each plus Nat (3 rows) fill all 2499 rows and still check.
        many = ''.join(f'def T{i} : Type := %type\ndef c{i} : T{i} := %ctor\n'
                       for i in range(1248))
        r = check(many + NAT + REC + 'def one : Nat := succ zero\n')
        assert r.returncode == 0, r.stderr[-400:]
        # One more row overflows with a distinct message naming the culprit.
        r = check(many + NAT + REC + 'def T : Type := %type\ndef c : T := %ctor\n')
        assert r.returncode == 1, r
        assert r.stderr.strip() == (f'{source}:2501: declaration T failed: too many inductive types '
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
        assert r.stderr.strip() == (f'{source}:2500: declaration T2499 failed: too many inductive types '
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
        ('lost family level', 'b = [p + 1] - 1\n[k] = 21\n', 'b = 0\n[k] = 21\n',
         PARAMETRIC_REJECT['raised alias'], 0),
        ('no level check', 'if [b + 2] != 0 goto reject\nb = [b + 1]\nif [b + 2] != cut goto reject\n',
         'b = [b + 1]\nif [b + 2] != cut goto reject\n', PARAMETRIC_REJECT['raised arrow'], 0),
        ('no lifted positivity', 'if p == node goto reject\nif p < node goto positive\n',
         'if p <= node goto positive\n', PARAMETRIC_REJECT['raised negative alias'], 0),
        ('any parameter order', 'if [b + 1] != sub goto family_done\n', '',
         PARAMETRIC_REJECT['swapped parameters'], 0),
        ('iota misses recursive fields', 'cut = sub\nq = [p + 3]\ncut = cut + [q + 2]\n',
         'cut = sub\n', PARAMETRIC_ACCEPT['list length'], 1),
        ('hypothesis keeps the major indices', 'if [p + 3] != 0 goto iota_indexed\n', '',
         INDEXED_ACCEPT['vec stuck iota'], 1),
        ('substitution innermost first', 'cut = [k - 1]\np = [k - 5]\n', 'cut = [k - 4]\ncut = cut - [k - 1]\ncut = cut - 1\np = [k - 5]\n',
         INDEXED_ACCEPT['two indices and walk'], 1),
        ('no hypothesis index remap', '[9956] = lift - cut - sub\n', '[9956] = 0\n',
         INDEXED_ACCEPT['vec stuck iota'], 1),
        ('result parameters unchecked', 'if [b] != 1 goto family_done\nif [b + 1] != sub goto family_done\n', '',
         INDEXED_REJECT['wrong result parameter'], 0),
        ('no lambda index check', 'if [b] == 5 goto index_app\nindex_bad:\n', 'if [b] == 5 goto index_app\ngoto index_walk\nindex_bad:\n',
         INDEXED_REJECT['lambda index'], 0),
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
