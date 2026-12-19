import FormLang.Machine.Guard
import FormLang.Machine.UserEntry
import FormLang.Machine.SessionTrap

namespace FormLang.Machine.GuardEnter
open Proc
open InstalledGates (get slot congrGet)

theorem gate {m n : RAM} (keep : Guard.Keep m n) (j : Fin 33) :
    InstalledGates.fetch n j.val = InstalledGates.fetch m j.val := by
  unfold InstalledGates.fetch slot
  have eq (a b : Nat) (l : 0x123000 ≤ a) (u : a+b ≤ 0x123280) : get n a b = get m a b := by
    exact congrGet (by omega) fun p _ _ => keep p (.inr (by omega))
  rw [eq _ 2 (by omega) (by omega), eq _ 4 (by omega) (by omega),
    eq _ 2 (by omega) (by omega), eq _ 8 (by omega) (by omega)]

theorem fields {f : File} {before : BootPages.RAM} {n : RAM}
    (keep : Guard.Keep (BootRAM.pushed f before) n) :
    get n 0x123004 8 = 0x16d000 ∧ get n 0x123066 2 = 104 ∧
    get n 0x12202a 2 = 0x3000 ∧ get n 0x12202c 1 = 0x12 := by
  have h : Guard.Keep (BootRAM.setup f before) n := by
    intro p hp
    unfold Guard.desc at hp
    exact (keep p hp).trans (BootRAM.frame f before p (by omega))
  obtain ⟨a,b,c,d⟩ := BootRAM.fields f before
  refine ⟨Eq.trans ?_ a, Eq.trans ?_ b, Eq.trans ?_ c, Eq.trans ?_ d⟩
  all_goals
    apply congrGet (by decide)
    intro p l u
    apply h
    unfold Guard.desc
    omega

theorem trap (k : Kernel.Image) (m : RAM) (a : UserEntry.Arrival) (bp : Word) :
    Guard.Keep m (SessionTrap.initial k (UserEntry.ram a m) (UserEntry.words a) bp).frame.mem := by
  intro p hp
  unfold Guard.desc at hp
  change writeLE (PackedTrap.writeFrame (UserEntry.ram a m) 0x16cf50 (UserEntry.words a))
    0x16cf48 0x1004bd 8 p = m p
  rw [write_away, TrapFrame.footprint]
  · cases a with
    | vector => rfl
    | syscall =>
      apply write_away
      intro i hi e
      rw [← e, UInt64.toNat_add, UInt64.toNat_ofNat'] at hp
      have h : (0x122050 : Word).toNat = 0x122050 := rfl
      omega
  · rw [UserEntry.length]
    intro i hi e
    rw [← e, UInt64.toNat_add, UInt64.toNat_ofNat'] at hp
    have h : (0x16cf50 : Word).toNat = 0x16cf50 := rfl
    omega
  · intro i hi e
    rw [← e, UInt64.toNat_add, UInt64.toNat_ofNat'] at hp
    have h : (0x16cf48 : Word).toNat = 0x16cf48 := rfl
    omega

end FormLang.Machine.GuardEnter
