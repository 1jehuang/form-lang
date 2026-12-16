import FormLang.Stage2.TermParserGuestContracts

/-!
# Cuts in the action stream of `parse.form` reflection

These are the individual lists written between guest control points. The
links to `scanWord` and `emit` below check their definitions against the
existing executable quotation algorithm, including the order of APPLYs.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open TermQuote

def digit (b : Bool) : Nat := if b then 4 else 5

def push (bs : List Bool) (b : Bool) := if b || !bs.isEmpty then b :: bs else bs

def scan : Nat → Nat → List Bool → List Bool
  | 0, _, bs => bs
  | n+1, v, bs => scan n ((v+v) % 2^64) (push bs (decide (v ≥ 2^63)))

theorem scan_eq (w : Nat) : scan 64 w [] = scanWord w := by rfl

def copies (op n : Nat) := (List.replicate n [op,0]).flatten

theorem copies_succ (op n : Nat) : copies op (n+1) = [op,0] ++ copies op n := by
  rw [copies, List.replicate_succ, List.flatten_cons]; rfl

theorem copies_length (op n : Nat) : (copies op n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, List.length_append, ih, Nat.mul_succ, Nat.add_comm]; rfl

def binders : List Nat :=
  [0,3,3,0, 0,4,3,0,
   1,2,3,0,1,3,4,0,3,0,
   1,3,3,0,1,4,4,0,3,0,
   1,4,3,0]

def domains : Nat → Nat → List Nat
  | 0, slot => [1,4+slot,3,0,1,5+slot]
  | n+1, slot => [1,5+slot,3,0] ++ domains n (slot+1)

def header (d : Nat) := binders ++ domains d 0 ++ copies 4 (d+1) ++ [3,0,1,5,3,0]

def variables (bs : List Bool) := bs.flatMap fun b => [1,digit b]

def digits (w : Nat) : List Bool := if w = 0 then [] else scanWord w

def field (w : Nat) := variables (digits w) ++ [1,3] ++ copies 6 ((digits w).length+1)

def row (ws : List Nat) := [1,2] ++ ws.flatMap field

def footer (n : Nat) := [1,1] ++ copies 6 n ++ copies 5 7

theorem emit_eq (i : Nat) {rs : List (List Nat)} (sizes : ∀ r ∈ rs, r.length = width i) :
    emit (width i) rs = header (width i) ++ rs.flatMap row ++ footer rs.length := by
  unfold emit
  rw [pc_end sizes, Nat.mul_div_cancel _ (width_pos i), footer, ← List.append_assoc,
    ← List.append_assoc]
  unfold width
  split <;> rfl

theorem digits_length {w : Nat} (fit : w < 2^64) : (digits w).length = significant w := by
  unfold digits
  split
  · subst w; rfl
  · rw [scanWord_eq fit, bits_length]

theorem variables_length (bs : List Bool) : (variables bs).length = 2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (1 :: digit b :: variables bs).length = _
    simp only [List.length_cons, ih]; omega

theorem field_length (w : Nat) : (field w).length = 4 + 4*(digits w).length := by
  simp only [field,List.length_append,variables_length,List.length_cons,List.length_nil,copies_length]
  omega

theorem header_length (i : Nat) : (header (width i)).length = 46 + 6 * width i := by
  unfold width
  split <;> rfl

end FormLang.Stage2.TermParserGuest.Reflection
