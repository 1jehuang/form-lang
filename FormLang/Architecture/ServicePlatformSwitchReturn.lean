import FormLang.Architecture.ServicePlatformSwitchSegments
import FormLang.Architecture.ServicePlatformSwitchPops
import FormLang.Architecture.ServicePlatformSwitchDead
import FormLang.Architecture.ServicePlatformSwitchRegs

/-! Execute the linked restore bytes on the slot view. Success still assumes legal segment loads. -/
namespace FormLang.Architecture.ServicePlatformSwitchReturn
open Sys.X86Trap (St)

/-- Consume a five-instruction segment prefix followed by the slot decoder.
Reject extra bytes and do not use a fall-through IRET as a selector. -/
def run (code : ByteArray) (s : St) (fuel : Nat) : Option St := do
  guard (5 ≤ fuel)
  let (rest,u) ← ServicePlatformSwitchSegments.run 5 code.data.toList s
  let (tail,t) ← ServicePlatformSwitchPops.run (fuel-5) rest u
  guard tail.isEmpty
  return t

private theorem finish (x : Option (List UInt8 × St)) (t : St) :
    (x.bind fun r => (if r.1.isEmpty = true then some () else failure).bind fun _ => some r.2) =
      some t ↔ x = some ([],t) := by
  rcases x with _ | ⟨_ | ⟨_,_⟩,v⟩ <;> simp [failure]

theorem exact (s t : St) (fuel : Nat) :
    run PairedImage.restoreBytes s fuel = some t ↔
      fuel = 22 ∧ BootRestore.executeCode PairedImage.restoreBytes s = some t := by
  by_cases h : 5 ≤ fuel
  · have pre := ServicePlatformSwitchSegments.pinned s []
    simp only [List.append_nil] at pre
    simp only [run,guard,ite_eq_left h,pure,Option.bind_eq_bind,Option.bind_some,pre]
    rw [finish,ServicePlatformSwitchPops.exact,ServicePlatformSwitchDead.dead s 0 s.rflags]
    exact and_congr (by omega) Iff.rfl
  · simp [run,guard,h,failure,show fuel ≠ 22 by omega]

theorem pinned (s : St) : run PairedImage.restoreBytes s 22 =
    BootRestore.executeCode PairedImage.restoreBytes s := by
  have eq (t : St) : run PairedImage.restoreBytes s 22 = some t ↔
      BootRestore.executeCode PairedImage.restoreBytes s = some t := by
    simp only [exact, true_and, eq_self]
  cases h : BootRestore.executeCode PairedImage.restoreBytes s with
  | some t => exact (eq t).mpr h
  | none =>
    cases g : run PairedImage.restoreBytes s 22 with
    | none => rfl
    | some t => have z := (eq t).mp g; rw [h] at z; contradiction

/-- Use the live CPU's GPRs. The translated stack image in the slot view
supplies every one of the fifteen POP results. -/
def restore (code : ByteArray) (x : Backend.X64.XSt) (i : Bool) (scratch : St) : Option St :=
  run code (ServicePlatformSwitchRegs.live x (BootRestore.view x i scratch)) 22

theorem restore_eq (x : Backend.X64.XSt) (i : Bool) (scratch : St) :
    restore PairedImage.restoreBytes x i scratch =
      BootRestore.executeCode PairedImage.restoreBytes (BootRestore.view x i scratch) := by
  rw [restore,pinned,ServicePlatformSwitchRegs.dead]

#print axioms restore_eq
#print axioms exact
#print axioms pinned
end FormLang.Architecture.ServicePlatformSwitchReturn
