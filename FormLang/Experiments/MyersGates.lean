import Std.Tactic.BVDecide

namespace FormLang.MyersGates

abbrev Table := BitVec 16
abbrev Index := BitVec 4
abbrev Op := BitVec 2

def gate (op : Op) (a b : Table) : Table :=
  if op == 0 then a &&& b else if op == 1 then a ||| b else
  if op == 2 then a ^^^ b else ~~~a &&& b

-- Rows P + 2 E + 4 M + 8 S. Free prefix U=P&E, S independent.
def pv : Table := 0xaaaa
def eq : Table := 0xcccc
def mv : Table := 0xf0f0
def sum : Table := 0xff00
def xh := (sum ^^^ pv) ||| eq
def ph := mv ||| ~~~(pv ||| xh)
def mh := pv &&& xh

def pick (i : Index) (t u v w : Table) : Table :=
  if i == 0 then pv else if i == 1 then eq else if i == 2 then mv
  else if i == 3 then sum else if i == 4 then (pv &&& eq) else if i == 5 then 0xffff
  else if i == 6 then t else if i == 7 then u else if i == 8 then v else if i == 9 then w else if i == 10 then (eq ||| mv) else 0

/-- Ignore rows where Pv and Mv overlap, giving competitors extra freedom. -/
def agrees (a b : Table) := (a &&& ~~~(pv &&& mv)) = (b &&& ~~~(pv &&& mv))

theorem not_free (i : Index) :
    ¬ agrees (pick i 0 0 0 0) ph ∧ ¬ agrees (pick i 0 0 0 0) mh ∧ ¬ agrees ph mh := by
  unfold pick agrees ph mh xh pv eq mv sum
  bv_decide

theorem six :
    let u := pv &&& eq
    let a := gate 1 pv eq
    let b := gate 2 a 0xffff
    let c := gate 3 sum b
    let d := gate 3 sum pv
    gate 1 c mv = ph ∧ gate 1 u d = mh := by decide

/-- Arbitrary straight-line DAG, including shared intermediates. Each gate
can access any prior output, P/E/M, the sum, P&E, E|M and constants. Unused
source indices map to zero. The last live gate must give one target. The
other must be a prior gate (neither target is a free input). Shorter programs
can be padded with unused gates before the last. No assumptions on S.
The SAT certificate is checked by the Lean kernel. -/
theorem no_five (a b c d e : Op) (i j k l m n o p q r : Index) :
    let f := fun x => pick x 0 0 0 0
    let t := gate a (f i) (f j)
    let g := fun x => pick x t 0 0 0
    let u := gate b (g k) (g l)
    let h := fun x => pick x t u 0 0
    let v := gate c (h m) (h n)
    let s := fun x => pick x t u v 0
    let w := gate d (s o) (s p)
    let z := fun x => pick x t u v w
    let y := gate e (z q) (z r)
    ¬ ((agrees y ph ∧ (agrees t mh ∨ agrees u mh ∨ agrees v mh ∨ agrees w mh)) ∨
       (agrees y mh ∧ (agrees t ph ∨ agrees u ph ∨ agrees v ph ∨ agrees w ph))) := by
  unfold gate pick agrees ph mh xh pv eq mv sum
  bv_decide (config := {timeout := 45})

end FormLang.MyersGates
