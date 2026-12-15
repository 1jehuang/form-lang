import FormLang.Architecture.ServicePlatformRouteFlags

namespace FormLang.Architecture.ServicePlatformFrontRax
open BootSerialReturn Backend.X64ShippedAccept

def set (s : S) (v : Nat) : S := {s with x := s.x.set 0 v}

private theorem overwrite (lsr : Nat → Nat) (s : S) (v : Nat) :
    BootSerialReturn.exec lsr (.movRaxMem 3 32) 4 (set s v) =
    BootSerialReturn.exec lsr (.movRaxMem 3 32) 4 s := by
  have shadow (f : Nat → Nat) (w : Nat) : X86.upd (X86.upd f 0 v) 0 w = X86.upd f 0 w := by
    funext i
    by_cases h : i = 0 <;> simp [X86.upd, h]
  simp only [BootSerialReturn.exec, set, Backend.X64.XSt.set, shadow]
  rfl

theorem run {m lsr} {s t : S} {n} (h : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (pc : s.pc = 0x1003cc) (r : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) s t n)
    (endpc : t.pc = BootSerialAccess.outer.ra) (v : Nat) :
    BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (set s v) t n := by
  rw [h, code_eq staged_receipt] at r ⊢
  cases r with
  | refl => exact False.elim ((show 0x1003cc ≠ BootSerialAccess.outer.ra by decide) (pc.symm.trans endpc))
  | step f rest =>
    have fetch : fixed s.pc = some (.movRaxMem 3 32, 4) := by rw [pc]; decide
    rw [fetch] at f
    cases f
    refine .step fetch ?_
    rw [overwrite]
    exact rest

#print axioms run
end FormLang.Architecture.ServicePlatformFrontRax
