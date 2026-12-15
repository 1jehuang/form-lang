import FormLang.Architecture.ServiceResidentPages
import FormLang.Architecture.ServicePilotNormal
import FormLang.Architecture.ServicePilotMode
import FormLang.Architecture.ServicePilotPorts
import FormLang.Sys.KReadyX64

/-! Resident development admission. Check the file's actual loaded ranges,
not just the presence of a byte pattern somewhere. The identity test in the
build gate additionally compares the entire image to its embedded witness.
These checks do not prove that C executes the calls or that a loader ran. -/
namespace FormLang.Architecture.ServiceResidentImage
open Sys.KBootPages (le)
open ServicePilotRetirement (Checks)
open Sys.KReady.X64 (program expected)

/-- Extensional version of the native normal-return preconditions. No
requirement that pilot-only controller/receipt bytes match. -/
def guest (b : ByteArray) :=
  ServicePilotOnly.check b && ServicePilotRestore.taskCheck b &&
  ServicePilotCode.check b && ServicePilotIDT.check b &&
  ServicePilotHandler.check b && ServicePilotTerminal.check b &&
  ServicePilotReset.check b && ServicePilotReturn.check b

theorem guest_iff {b : ByteArray} : guest b ↔ Checks b := by
  simp only [guest, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨i,t⟩,c⟩,d⟩,h⟩,e⟩,r⟩,a⟩; exact ⟨i,t,c,d,h,e,r,a⟩
  · rintro ⟨i,t,c,d,h,e,r,a⟩; exact ⟨⟨⟨⟨⟨⟨⟨i,t⟩,c⟩,d⟩,h⟩,e⟩,r⟩,a⟩

def startup (b : ByteArray) := ServicePilotMode.entryCheck b && ServicePilotMode.check b &&
  ServicePilotPorts.check b && ServicePilotReset.initialCheck b

def layout (b : ByteArray) := decide (b.size = 105928 ∧
  ServiceResidentPages.field b 0 16 = 0x7d8 ∧ ServiceResidentPages.field b 1 20 = 0x1c1f0 ∧
  ServiceResidentPages.field b 2 12 = 0x11e000 ∧ ServiceResidentPages.field b 2 16 = 0xcef ∧
  ServiceResidentPages.field b 3 4 = 0x19000 ∧ ServiceResidentPages.field b 3 16 = 0x1a2)

/-- Each pair is a physical PC and the required CALL target. The first
CALL enters the controller. The others are the scheduler hit, guest,
supervisor staging reset and final scheduler miss respectively. -/
def calls : List (Nat × Nat) := [(0x1003d5,0x11e160),(0x11e54b,0x11ec40),
    (0x11e70e,0x10040f),(0x11e727,0x1006c0),(0x11eb14,0x11ec40)]

def offset (pc : Nat) := if pc < 0x101000 then pc - 0x100000 + 0x1000
    else pc - 0x11e000 + 0x18000

def target (b : ByteArray) (pc : Nat) : Option Nat := do
  let off := offset pc
  guard (off + 5 ≤ b.size ∧ le b off 1 = 0xe8)
  let d := le b (off+1) 4
  return if d < 2^31 then pc+5+d else pc+5+d-2^32

def linked (b : ByteArray) := calls.all (fun c => target b c.1 == some c.2) &&
  b.extract 0x18c40 0x18cef == (⟨expected.toArray⟩ : ByteArray)

def check (b : ByteArray) := ServiceResidentPages.check b && layout b &&
  startup b && guest b && linked b

variable {b : ByteArray}

theorem parts (h : check b) : ServiceResidentPages.check b ∧ layout b ∧
    startup b ∧ Checks b ∧ linked b := by
  simp only [check,Bool.and_eq_true,guest_iff] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem call (h : check b) {pc dest : Nat} (mem : (pc,dest) ∈ calls) :
    target b pc = some dest ∧
    ((0x100000 ≤ pc ∧ pc+5 ≤ 0x1007d8) ∨ (0x11e000 ≤ pc ∧ pc+5 ≤ 0x11ecef)) := by
  have sites := (parts h).2.2.2.2
  simp only [linked, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at sites
  refine ⟨sites.1 _ mem,?_⟩
  simp [calls] at mem
  omega

/-- The scheduler decodes from the controller segment of this file, at
both the successful-probe and idle-probe CALL destinations. -/
theorem scheduler (h : check b) :
    Backend.X64.Invoke.Decodes program (b.extract 0x18c40 0x18cef).data.toList ∧
    target b 0x11e54b = some 0x11ec40 ∧ target b 0x11eb14 = some 0x11ec40 ∧
    ServiceResidentPages.field b 2 12 + (0x18c40 - 0x18000) = 0x11ec40 ∧
    ServiceResidentPages.field b 2 16 = 0x18cef - 0x18000 := by
  obtain ⟨_,l,_,_,sites⟩ := parts h
  simp only [layout,decide_eq_true_eq] at l
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at sites
  refine ⟨?_,(call h (by simp [calls])).1,(call h (by simp [calls])).1,by omega,by omega⟩
  rw [sites.2]
  simpa using Sys.KReady.X64.decoded

/-- Admission discharges the file obligations, not the dynamic caller
ABI. The result includes the exact guest answer, erasure of both pages
and the saved frame, a dead token, and the guest instruction bound. -/
theorem normal (h : check b) {q x} (input : ServicePilotNormal.Input b q x)
    (scratch : Sys.X86Trap.St) (m : BootByteWalk.Bytes) (gf : Nat → Nat) :
    ∃ u z out n, ServicePilotNormal.Execution b q x scratch m gf u z out n :=
  ServicePilotNormal.execute (parts h).2.2.2.1 input scratch m gf

end FormLang.Architecture.ServiceResidentImage
