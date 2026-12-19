import FormLang.Machine.PhysicalFetch
import FormLang.Machine.BootRAM
import FormLang.Machine.TimerWake
import FormLang.Machine.ReturnBytes

namespace FormLang.Machine.TrapFrame
open Proc TrapReturn PhysicalFetch

/-- Byte exclusion, including frames that wrap around address zero. -/
theorem footprint (m : RAM) (b x : Word) (xs : TrapStart.Words)
    (h : ∀ i < 8 * xs.length, b + UInt64.ofNat i ≠ x) :
    PackedTrap.writeFrame m b xs x = m x := by
  induction xs generalizing b with
  | nil => rfl
  | cons v xs ih =>
    rw [List.length_cons] at h
    rw [PackedTrap.writeFrame, write_away _ _ _ _ _ (fun i hi => h i (by omega))]
    apply ih
    intro i hi
    have e := h (8+i) (by omega)
    rw [UInt64.ofNat_add, ← UInt64.add_assoc] at e
    exact e

theorem timerFootprint (m : RAM) (sp : Word) (r : TrapStart.GPR) (ip flags : W) (x : Word)
    (hs : ∀ i < 176, TimerWake.base sp + UInt64.ofNat i ≠ x)
    (ht : ∀ i < 8, TimerWake.tick + UInt64.ofNat i ≠ x) :
    TimerWake.memory m sp r ip flags x = m x := by
  rw [TimerWake.memory, write_away _ _ _ _ _ ht, TimerWake.saved]
  exact footprint _ _ _ _ hs

variable {f : File} {m : RAM}

private theorem bound (ok : BootElf.accept f = true) : (text f).limit ≤ 0x121000 := by
  have sz := (BootElf.checked ok).2.2.2.1
  simp only [text, codeView]
  omega

private theorem above (ok : BootElf.accept f = true) {a : Nat} (ha : a < (text f).limit)
    (b : Word) (lo : 0x121000 ≤ b.toNat) (hi : b.toNat ≤ 0x16d020) :
    ∀ i < 176, b + UInt64.ofNat i ≠ UInt64.ofNat a := by
  have := bound ok
  intro i h e
  have t := congrArg UInt64.toNat e
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at t
  omega

theorem timer (ok : BootElf.accept f = true) (init : intact f m) {sp : Word}
    (h : TimerWake.normal sp) (r : TrapStart.GPR) (ip flags : W) :
    intact f (TimerWake.memory m sp r ip flags) := by
  unfold TimerWake.normal at h
  have b : (TimerWake.base sp).toNat = sp.toNat / 16 * 16 - 176 := by
    rw [TimerWake.base, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro a l u
  rw [timerFootprint _ _ _ _ _ _ (above ok u _ (by omega) (by omega))
    (fun i hi => above ok u TimerWake.tick (by decide) (by decide) i (by omega))]
  exact init a l u

theorem entry (ok : BootElf.accept f = true) (init : intact f m)
    (xs : TrapStart.Words) (len : xs.length = 22) :
    intact f (writeLE (PackedTrap.writeFrame m 0x16cf50 xs) 0x16cf48 0x1004bd 8) := by
  intro a l u
  rw [write_away _ _ _ _ _ (fun i hi => above ok u 0x16cf48 (by decide) (by decide) i (by omega)),
    footprint _ _ _ _ (fun i hi => above ok u 0x16cf50 (by decide) (by decide) i (by omega))]
  exact init a l u

theorem savedRSP (ok : BootElf.accept f = true) (init : intact f m) (sp : Word) :
    intact f (writeLE m 0x122050 sp 8) := by
  intro a l u
  rw [write_away _ _ _ _ _ (fun i hi => above ok u 0x122050 (by decide) (by decide) i (by omega))]
  exact init a l u

theorem returnAt (init : intact f m) (b : Word)
    (h : ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit →
      ∀ i < 176, b + UInt64.ofNat i ≠ UInt64.ofNat a) :
    intact f (ReturnBytes.write m b) := by
  intro a l u
  have off (k i : Nat) (hk : k+i < 176) :
      b + UInt64.ofNat k + UInt64.ofNat i ≠ UInt64.ofNat a := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact h a l u _ hk
  rw [ReturnBytes.frame _ _ _ (fun i hi =>
    ⟨off 144 i (by omega), off 168 i (by omega), off 152 i (by omega)⟩)]
  exact init a l u

theorem restore (ok : BootElf.accept f = true) (init : intact f m) :
    intact f (ReturnBytes.write m 0x16cf50) :=
  returnAt init _ (fun _ _ u => above ok u 0x16cf50 (by decide) (by decide))

end FormLang.Machine.TrapFrame
