import FormLang.Experiments.Utf8Cost
import FormLang.Experiments.Utf8Stream

namespace FormLang.Utf8.Lookup
open FormLang.Utf8Min

/-- Boolean reduction after looking up three table bytes and computing the
    earlier-lead sign mask. Accumulate errors without an early exit. -/
def reduce (a b c mask acc : BitVec 8) := acc ||| ((a &&& b &&& c) ^^^ mask)

def lane (p q r c : UInt8) (acc : BitVec 8) : BitVec 8 :=
  reduce (fetch prevHi (p.toBitVec.extractLsb' 4 4)) (fetch prevLo (p.toBitVec.truncate 4))
    (fetch currHi (c.toBitVec.extractLsb' 4 4))
    ((sat q.toBitVec 96 ||| sat r.toBitVec 112) &&& 128) acc

theorem lane_zero (p q r c : UInt8) (acc : BitVec 8) :
    lane p q r c acc = 0 ↔ acc = 0 ∧ check p q r c = true := by
  have rule (a b : BitVec 8) : acc ||| (a ^^^ b) = 0 ↔ acc = 0 ∧ a = b := by bv_decide
  rw [lane, sign_mask, reduce, rule, check, beq_iff_eq]
  simp [flags, BitVec.le_def, ge_iff_le]

def foldErrors (p q r : UInt8) (acc : BitVec 8) : List UInt8 → BitVec 8
  | [] => lane p q r 0 acc
  | c :: cs => foldErrors c p q (lane p q r c acc) cs

theorem fold_zero (xs : List UInt8) (p q r : UInt8) (acc : BitVec 8) :
    foldErrors p q r acc xs = 0 ↔ acc = 0 ∧ stream p q r xs = true := by
  induction xs generalizing p q r acc with
  | nil => exact lane_zero p q r 0 acc
  | cons c cs ih => simp only [foldErrors, ih, lane_zero, stream, Bool.and_eq_true, and_assoc]

theorem valid_iff (xs : List UInt8) : foldErrors 0 0 0 0 xs = 0 ↔ Valid xs := by
  rw [fold_zero, stream_iff_valid, and_iff_right rfl]

-- A three-gate straight-line DAG with free constants, unrestricted fanout,
-- and arbitrary operand order. Padding by OR-self includes shorter programs.
private def gate (op : BitVec 2) (x y : BitVec 8) :=
  if op == 0 then x &&& y else if op == 1 then x ||| y else
  if op == 2 then x ^^^ y else ~~~x &&& y

private def pick (i : BitVec 4) (a b c m e t u : BitVec 8) :=
  if i == 0 then a else if i == 1 then b else if i == 2 then c else if i == 3 then m
  else if i == 4 then e else if i == 5 then t else if i == 6 then u else if i == 7 then 255 else 0

def three (x y z : BitVec 2) (i j k l n o : BitVec 4) (a b c m e : BitVec 8) :=
  let at0 := fun s => pick s a b c m e 0 0
  let t := gate x (at0 i) (at0 j)
  let at1 := fun s => pick s a b c m e t 0
  let u := gate y (at1 k) (at1 l)
  let at2 := fun s => pick s a b c m e t u
  gate z (at2 n) (at2 o)

-- Even restricted to the actual table images and the two carry mask values,
-- a three-gate network cannot implement this update on every lane.
theorem no_three (x y z : BitVec 2) (i j k l n o : BitVec 4) :
    ¬ ∀ (a b c : BitVec 4) (carry : Bool) (e : BitVec 8),
      let u := fetch prevHi a
      let v := fetch prevLo b
      let w := fetch currHi c
      let m : BitVec 8 := if carry then 128 else 0
      three x y z i j k l n o u v w m e = reduce u v w m e := by
  intro h
  have base := h 8 6 0 false 0
  have hi := h 13 6 0 false 0
  have lo := h 15 6 10 false 0
  have lo' := h 15 2 10 false 0
  have cur := h 8 6 10 false 0
  have mask := h 8 6 0 true 0
  have acc := h 8 6 0 false 1
  clear h
  dsimp only at *
  unfold three gate pick reduce fetch prevHi prevLo currHi at *
  bv_decide

theorem four (a b c m e : BitVec 8) :
    gate 1 e (gate 2 (gate 0 (gate 0 a b) c) m) = reduce a b c m e := by rfl

end FormLang.Utf8.Lookup
