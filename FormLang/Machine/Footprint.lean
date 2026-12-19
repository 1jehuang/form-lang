import FormLang.Machine.SlotFit
import FormLang.Machine.BodyGuard

namespace FormLang.Machine.Footprint
open Proc

def Away (s : Stmt) (f : Frame) (a : Word) : Prop :=
  match s with
  | .store w x _ d => ∀ j < w.bytes, x.get f + d + UInt64.ofNat j ≠ a
  | _ => True

theorem body_safe {k : Nat} {f : Frame} {s : Stmt} (ok : SlotFit.bounded k s = true)
    (no : match s with
      | .store w x _ d => BodyGuard.Away f (x.get f + d) w.bytes
      | _ => True) : BodyGuard.Safe f s := by
  cases s <;> simp [BodyGuard.Safe, SlotFit.bounded] at ok no ⊢ <;> first | exact no | omega

private theorem slot {k i : Nat} {f : Frame} {a : Word}
    (sized : f.sp.toNat + (frameSize k).toNat = f.bp.toNat)
    (outside : a.toNat < f.sp.toNat ∨ f.bp.toNat ≤ a.toNat)
    (hk : k ≤ 4000) (hi : i < k) (v : Word) : (f.write i v).mem a = f.mem a := by
  apply write_away _ (f.slot i) v a 8
  intro j hj eq
  obtain ⟨hd, hl⟩ := SlotFit.slot_extent hk hi
  have e := congrArg UInt64.toNat eq
  rw [Frame.slot, UInt64.toNat_add, UInt64.toNat_sub, hd, UInt64.toNat_ofNat'] at e
  have top : f.bp.toNat < 2^64 := f.bp.toBitVec.isLt
  have shift : 2^64 - 8*(i+1) + f.bp.toNat = (f.bp.toNat - 8*(i+1)) + 2^64 := by omega
  rw [shift, Nat.add_mod_right, Nat.mod_eq_of_lt (show f.bp.toNat - 8*(i+1) < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem stable {k : Nat} {f : Frame} {s : Stmt} {fall : Nat} {r : Regs} {o : Out}
    (ev : s.eval fall f r = some o) (b : BodyGuard.Body s) (ok : SlotFit.bounded k s = true)
    (sized : f.sp.toNat + (frameSize k).toNat = f.bp.toNat) (a : Word)
    (outside : a.toNat < f.sp.toNat ∨ f.bp.toNat ≤ a.toNat) (no : Away s f a) :
    o.frame.mem a = f.mem a := by
  have hk := SlotFit.limit ok
  cases s <;> simp only [BodyGuard.Body, Away, Stmt.eval, Option.some.injEq,
    Option.map_eq_some_iff, SlotFit.bounded, Bool.and_eq_true, decide_eq_true_eq] at b no ev ok
  all_goals try contradiction
  case binary => obtain ⟨_, _, ev⟩ := ev; subst o; exact slot sized outside hk ok.2.1.1 _
  all_goals subst o
  case store => exact write_away _ _ _ _ _ no
  case jump => rfl
  case branch => rfl
  all_goals exact slot sized outside hk (by omega) _

end FormLang.Machine.Footprint
