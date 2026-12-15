import FormLang.Architecture.ServicePlatformIntFrame
import FormLang.Architecture.BootInterrupt

namespace FormLang.Architecture.ServicePlatformYieldSave
open BootByteWalk (Bytes word readLE)
open ServicePlatformFirstWrites (put readback)

private def push (m : Bytes) (sp : Nat) : List Nat → Bytes
  | [] => m
  | v :: vs => push (put m (sp-8) v) (sp-8) vs

/-- Save the linked register sequence below the seven interrupt and stub words. -/
def saveAt (i : Bool) (m : Bytes) (r : Nat → Nat) : Bytes :=
  push m (BootInterrupt.frame i + 120) (BootInterrupt.regs.map r)

def save (m : Bytes) (r : Nat → Nat) : Bytes := saveAt false m r

private theorem push_off (m : Bytes) (sp : Nat) (vs : List Nat) (a : Nat)
    (room : 8*vs.length ≤ sp) (sep : a < sp-8*vs.length ∨ sp ≤ a) :
    push m sp vs a = m a := by
  induction vs generalizing m sp with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at room sep
    rw [push, ih _ _ (by omega) (by omega), ServicePlatformFirstWrites.off _ _ _ _ (by omega)]

private theorem above (m : Bytes) (sp : Nat) (vs : List Nat) (room : 8*vs.length ≤ sp)
    (a n : Nat) (hi : sp ≤ a) : readLE (push m sp vs) a n = readLE m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE.eq_2 m a n, push_off _ _ _ _ room (.inr hi), ih _ (by omega)]

private theorem push_word (m : Bytes) (sp : Nat) (vs : List Nat) (room : 8*vs.length ≤ sp)
    (k : Nat) (hk : k < vs.length) : word (push m sp vs) (sp-8*(k+1)) = vs[k] % 2^64 := by
  induction vs generalizing m sp k with
  | nil => simp at hk
  | cons v vs ih =>
    simp only [List.length_cons] at room hk
    rw [push]
    cases k with
    | zero =>
      exact (above (put m (sp-8) v) (sp-8) vs (by omega) (sp-8) 8 (Nat.le_refl _)).trans (readback m (sp-8) v)
    | succ k =>
      rw [show sp-8*(k.succ+1) = sp-8-8*(k+1) by omega]
      exact ih _ _ (by omega) k (by omega)

private theorem save_size : 8 * BootInterrupt.regs.length = 120 := by decide

theorem off_at (i : Bool) (m : Bytes) (r : Nat → Nat) (a : Nat)
    (sep : a < BootInterrupt.frame i ∨ BootInterrupt.frame i + 120 ≤ a) :
    saveAt i m r a = m a := by
  apply push_off
  · rw [List.length_map, save_size]; omega
  · rw [List.length_map, save_size, Nat.add_sub_cancel]; exact sep

theorem pushed_at (i : Bool) (m : Bytes) (r : Nat → Nat) (k : Nat) (hk : k < BootInterrupt.regs.length) :
    word (saveAt i m r) (BootInterrupt.frame i + 120 - 8*(k+1)) = (r BootInterrupt.regs[k]) % 2^64 := by
  rw [saveAt, push_word _ _ _ (by rw [List.length_map, save_size]; omega) k
    (by rw [List.length_map]; exact hk), List.getElem_map]

theorem off (m : Bytes) (r : Nat → Nat) (a : Nat) (sep : a < 0x10cf50 ∨ 0x10cfc8 ≤ a) :
    save m r a = m a := by
  exact off_at false m r a sep

theorem pushed (m : Bytes) (r : Nat → Nat) (k : Nat) (hk : k < BootInterrupt.regs.length) :
    word (save m r) (0x10cfc8-8*(k+1)) = (r BootInterrupt.regs[k]) % 2^64 := by
  exact pushed_at false m r k hk

end FormLang.Architecture.ServicePlatformYieldSave
