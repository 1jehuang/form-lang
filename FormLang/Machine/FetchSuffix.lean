import FormLang.Machine.Sites

namespace FormLang.Machine.FetchSuffix
open Proc

theorem fetch {a b : Code} {base : Nat} (s : a.start = b.start) (l : a.limit = b.limit)
    (h : ∀ p, base ≤ p → p < a.limit → a.byte p = b.byte p) :
    ∀ p, base ≤ p → a.fetch p = b.fetch p := by
  intro p hp
  have bytes : (fun i => if p+i < a.limit then a.byte (p+i) else 0) =
      (fun i => if p+i < b.limit then b.byte (p+i) else 0) := by
    funext i
    rw [← l]
    split
    · exact h _ (by omega) ‹_›
    · rfl
  unfold Code.fetch
  rw [bytes, s, l]

private def advance (a : Code) : Nat → Nat → Option Nat
  | 0, p => some p
  | n+1, p => (a.fetch p).bind fun z => advance a n z.2

private theorem count {a : Code} {p q : Nat} {xs : List Ins} {t : Option Ctrl}
    (h : check a t p xs = some q) : advance a (Block.mk xs t).cost p = some q := by
  induction xs generalizing p with
  | nil =>
    cases t with
    | none => exact h
    | some c =>
      have e := one_eq.mp (show one a p (.transfer c) = some q from h)
      change advance a 1 p = _
      simp [advance, e]
  | cons i xs ih =>
    obtain ⟨r, e, rest⟩ := Option.bind_eq_some_iff.mp h
    have len : (Block.mk (i::xs) t).cost = (Block.mk xs t).cost + 1 := by
      simp [Block.cost, Nat.add_right_comm]
    rw [len, advance, one_eq.mp e]
    exact ih rest

private theorem agree {a b : Code} {base : Nat}
    (h : ∀ p, base ≤ p → a.fetch p = b.fetch p) (n p : Nat) (hp : base ≤ p) :
    advance a n p = advance b n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [advance, advance, ← h p hp]
    cases e : a.fetch p with
    | none => rfl
    | some z =>
      obtain ⟨i,q⟩ := z
      exact ih q (Nat.le_trans hp (Nat.le_of_lt (Code.bounded e).2.1))

theorem fall {a b : Code} {x y : Site} (u : verify a x.pc x.stmt = some x.fall)
    (v : verify b y.pc y.stmt = some y.fall) (pc : x.pc = y.pc) (cost : x.cost = y.cost)
    (fetch : ∀ p, x.pc ≤ p → a.fetch p = b.fetch p) : x.fall = y.fall := by
  have e : advance a x.cost x.pc = some x.fall := count u
  rw [agree fetch _ _ (Nat.le_refl _), pc, cost] at e
  exact Option.some.inj (e.symm.trans (count v))

end FormLang.Machine.FetchSuffix
