import FormLang.Machine.ReturnStack
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.BodyGuard
open Proc

def Body (s : Stmt) : Prop :=
  match s with
  | .enter .. | .call .. | .leave .. => False
  | _ => True

def Away (f : Frame) (a : Word) (n : Nat) : Prop :=
  ∀ e : Word, e = 0 ∨ e = 8 → ∀ i < 8, ∀ j < n,
    a + UInt64.ofNat j ≠ f.bp + e + UInt64.ofNat i

def Safe (f : Frame) : Stmt → Prop
  | .assign i _ | .binary i _ _ _ | .addr i _ | .load i _ _ _ | .capture i => i < 2^59
  | .store w a _ d => Away f (a.get f + d) w.bytes
  | _ => True

private theorem gap (p d e u v : Word) (lo : 8 ≤ d) (hi : d ≤ 4611686018427387904)
    (he : e ≤ 8) (hu : u < 8) (hv : v < 8) : p-d+u ≠ p+e+v := by
  bv_decide

theorem slotAway (f : Frame) (k : Nat) (hk : k < 2^59) : Away f (f.slot k) 8 := by
  intro e he i hi j hj
  have h : e ≤ 8 := by rcases he with rfl | rfl <;> decide
  apply gap f.bp (8 * UInt64.ofNat (k+1)) e _ _ _ _ h
  all_goals first | rw [UInt64.le_iff_toNat_le] | rw [UInt64.lt_iff_toNat_lt]
  all_goals simp [UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega

private theorem store (f : Frame) (a v : Word) (w : Width) (h : Away f a w.bytes) :
    (f.store a v w).sp = f.sp ∧ ReturnStack.Preserves f (f.store a v w) := by
  exact ⟨rfl,rfl,fun e he i hi => write_away _ _ _ _ _ (h e he i hi)⟩

private theorem slot (f : Frame) (k : Nat) (v : Word) (h : k < 2^59) :
    (f.write k v).sp = f.sp ∧ ReturnStack.Preserves f (f.write k v) :=
  store f (f.slot k) v .q (slotAway f k h)

theorem frame {f : Frame} {s : Stmt} {fall : Nat} {r : Regs} {o : Out}
    (ev : s.eval fall f r = some o) (b : Body s) (safe : Safe f s) :
    o.frame.sp = f.sp ∧ ReturnStack.Preserves f o.frame := by
  cases s <;> simp only [Body, Safe, Stmt.eval, Option.some.injEq, Option.map_eq_some_iff] at b safe ev
  all_goals try contradiction
  case binary => obtain ⟨_, _, ev⟩ := ev; subst o; exact slot _ _ _ safe
  all_goals subst o
  case store => exact store _ _ _ _ safe
  case jump => exact ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  case branch => exact ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  all_goals exact slot _ _ _ safe

end FormLang.Machine.BodyGuard
