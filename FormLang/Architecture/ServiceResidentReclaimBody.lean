import FormLang.Architecture.ServiceResidentReclaimObject
import FormLang.Backend.X64ResetAccess
import FormLang.Architecture.ServicePlatformInitDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (reset)
open Scrub.Low.Access (allowed attempt)
open ServiceResidentReset (enter)
open ServicePlatformInitDecode (Instruction)

/-- This interval excludes the return word and both save-pair slots. -/
def region (sp a : Nat) : Prop :=
  (sp-56 ≤ a ∧ a < sp-8) ∨ (0x11b900 ≤ a ∧ a < 0x11c100)

/-- At an arbitrary backend cut, the same memory supplies the pending
instruction and, if it has one, its operand. The RET slot is a separate
obligation: the backend relation stops just before RET. -/
structure Boundary (x : XSt) (p : Int) (t : XSt) : Prop where
  stable : Stable x t
  frame : ∀ a, ¬region (x.r RSP) a → t.m.mem a = (enter x).m.mem a
  object : Object t.m.mem
  pending : ∀ i, fetchX reset p = some i →
    Instruction (Prime.image t.m.mem) 0x1006c0 reset p i ∧ allowed p i ∧
    ∀ a w, attempt t i = some (a,w) → a % 8 = 0 ∧
      ∀ d < 8, region (x.r RSP) (a+d) ∧
        X86.xlate t.m (a+d) w = (some (a+d),t.m.tlb,0,t.m.mem)

#print axioms Boundary

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
