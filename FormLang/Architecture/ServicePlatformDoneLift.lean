import FormLang.Architecture.ServicePlatformDoneStep
import FormLang.Architecture.ServicePlatformDonePutc

namespace FormLang.Architecture.ServicePlatformDoneLift
open Backend.X64 Backend.X64.Dispatch BootSerialReturn
open ServicePlatformInitBytes (byte)
open ServicePlatformDoneStep (Path port)

private def Site (p : Nat) : Prop :=
  p = 0x101031 ∨ p = 0x101033 ∨ p = 0x101037 ∨ p = 0x101038 ∨ p = 0x10103a ∨
  p = 0x10103c ∨ p = 0x10103e ∨ p = 0x101042 ∨ p = 0x101043

private def Inv (s : S) : Prop :=
  s.pc = 0x101064 ∨ (Site s.pc ∧ ServicePlatformFinalText.Linked (byte s.x) ∧
    s.x.m.mem (s.x.r RSP) = 0x101064)

private theorem advance {s : S} {op len} (lsr : Nat → Nat) (site : Site s.pc)
    (h : ServicePlatformFinalText.Linked (byte s.x)) (ra : s.x.m.mem (s.x.r RSP) = 0x101064)
    (code : fixed s.pc = some (op,len)) : Inv (BootSerialReturn.exec lsr op len s) := by
  rcases site with p|p|p|p|p|p|p|p|p
  · rw [p, show fixed 0x101031 = some (.movAhAl,2) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x101033 = some (.movDx 0x3fd,4) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x101037 = some (.inAlDx,1) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x101038 = some (.testAl 32,2) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x10103a = some (.jz (-5),2) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p, jump] <;> split <;> simp
  · rw [p, show fixed 0x10103c = some (.movAlAh,2) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x10103e = some (.movDx 0x3f8,4) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x101042 = some (.outDxAl,1) by decide] at code
    cases code
    refine .inr ⟨?_, h, ra⟩
    simp [Site, BootSerialReturn.exec, p]
  · rw [p, show fixed 0x101043 = some (.ret,1) by decide] at code
    cases code
    exact .inl ra

private theorem path {lsr s t n} (r : BootSerialReturn.Run lsr fixed s t n) (i : Inv s) :
    Path lsr s t n := by
  induction r with
  | refl => exact .refl _
  | step code _ ih =>
    rcases i with stop | ⟨site,h,ra⟩
    · rw [stop,show fixed 0x101064 = none by decide] at code
      contradiction
    exact .step (port lsr h (by unfold Site at site; omega) code)
      (ih (advance lsr site h ra code))

theorem lift {lsr} {s t : S} {n} (h : ServicePlatformFinalText.Linked (byte s.x))
    (pc : s.pc = 0x101031) (ra : s.x.m.mem (s.x.r RSP) = 0x101064)
    (r : BootSerialReturn.Run lsr fixed s t n) : Path lsr s t n :=
  path r (.inr ⟨.inl pc,h,ra⟩)

#print axioms lift
end FormLang.Architecture.ServicePlatformDoneLift
