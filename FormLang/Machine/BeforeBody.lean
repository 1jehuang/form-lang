import FormLang.Machine.PhysicalFetch
import FormLang.Machine.Footprint

namespace FormLang.Machine.BeforeBody
open Proc PhysicalFetch

def avoids (b : Word) (tail : Option Ctrl) (t : CPU) : List Ins → Prop
  | [] => match tail with
    | none => True
    | some c => untouched t b (.transfer c)
  | i::xs => untouched t b (.plain i) ∧ ∀ u, i.exec t = some u → avoids b tail u xs

variable {f : File} {p q : Nat} {t : CPU}

private theorem headSafe {i : Decoded} (init : intact f t.f.mem)
    (dec : one (text f) p i = some q)
    (h : ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit → untouched t (UInt64.ofNat a) i) :
    safe f p t := by
  intro j r hj
  rw [view_eq init, one_eq.mp dec] at hj
  cases hj
  exact h

theorem transport {tail : Option Ctrl} {xs : List Ins}
    (init : intact f t.f.mem) (dec : check (text f) tail p xs = some q)
    (h : ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit → avoids (UInt64.ofNat a) tail t xs) :
    Before f (safe f) (Block.mk xs tail).cost p t := by
  induction xs generalizing p t with
  | nil =>
    cases tail with
    | none => exact True.intro
    | some c => exact ⟨headSafe (i := .transfer c) (q := q) init dec h, fun _ _ _ => True.intro⟩
  | cons i xs ih =>
    obtain ⟨r,hf,rest⟩ := Option.bind_eq_some_iff.mp dec
    have hs := headSafe init hf (fun a lo hi => (h a lo hi).1)
    have len : (Block.mk (i::xs) tail).cost = (Block.mk xs tail).cost + 1 := by
      simp [Block.cost, Nat.add_right_comm]
    rw [len, Before]
    refine ⟨hs, ?_⟩
    intro s u e
    have next := preserve init hs e
    cases ex : i.exec t with
    | none => simp [step, view_eq init, tick, one_eq.mp hf, ex] at e
    | some v =>
      simp [step, view_eq init, tick, one_eq.mp hf, ex] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ih next rest (fun a lo hi => (h a lo hi).2 _ ex)

/-- Exclude the protected byte from exactly the destination range, modulo 2^64.
Entry and call are outside this statement class. -/
def Away (m : Frame) (b : Word) : Stmt → Prop
  | .enter .. | .call .. => False
  | .assign i _ | .binary i .. | .addr i _ | .load i .. | .capture i => away (m.slot i) 8 b
  | .store w x v d => Footprint.Away (.store w x v d) m b
  | _ => True

theorem readOp {r : Reg} {x : Val} {b : Word} {tail : Option Ctrl} {xs : List Ins}
    (h : avoids b tail (t.set r (x.get t.f)) xs) : avoids b tail t (operand r x :: xs) := by
  refine ⟨by cases x <;> trivial, ?_⟩
  intro u e
  rw [operand_exec] at e
  cases e
  exact h

private theorem put {i : Nat} {b : Word} (h : away (t.f.slot i) 8 b) :
    avoids b none t [.put .ax (disp i)] := by
  refine ⟨?_, fun _ _ => True.intro⟩
  change away (t.f.bp + disp i) 8 b
  rwa [slot_eq]

private theorem arithmetic (op : Op) {i : Nat} {b : Word} (h : away (t.f.slot i) 8 b) :
    avoids b none t (op.code ++ [.put .ax (disp i)]) := by
  cases op <;> simp only [Op.code, List.cons_append, List.nil_append]
  all_goals refine ⟨True.intro, ?_⟩; intro u e; cases e
  all_goals first | exact put h | refine ⟨True.intro, ?_⟩
  all_goals intro v e; simp only [Ins.exec] at e
  all_goals try split at e
  all_goals cases e
  all_goals first | exact put h | refine ⟨True.intro, ?_⟩
  all_goals intro w e; simp only [Ins.exec] at e
  all_goals try split at e
  all_goals cases e; exact put h

private theorem lowered {b : Word} {s : Stmt} (h : Away t.f b s) :
    avoids b (lower s).tail t (lower s).body := by
  cases s <;> simp only [lower, Away, List.cons_append, List.nil_append] at h ⊢
  all_goals try contradiction
  all_goals repeat apply readOp
  case binary => exact arithmetic _ h
  case store => exact ⟨h, fun _ _ => True.intro⟩
  case jump => trivial
  case branch => exact ⟨True.intro, fun _ _ => True.intro⟩
  case leave => exact ⟨True.intro, fun _ _ => True.intro⟩
  all_goals first | exact put h | refine ⟨True.intro, ?_⟩; intro u e; cases e; exact put h

/-- Includes faulting prefixes. No successful evaluation or frame layout is required. -/
theorem before {s : Stmt} (init : intact f t.f.mem)
    (dec : verify (text f) p s = some q)
    (no : ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit → Away t.f (UInt64.ofNat a) s) :
    Before f (safe f) (lower s).cost p t :=
  transport init dec (fun a lo hi => lowered (no a lo hi))

end FormLang.Machine.BeforeBody
