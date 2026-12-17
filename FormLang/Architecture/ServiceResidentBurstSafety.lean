import FormLang.Architecture.ServiceResidentBurstAccess
import FormLang.Architecture.ServiceResidentBurstCode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a : Mark}
open ServicePilotLoadedText (decodeAt)

/-- Endpoint certificate for the fixed resident projection. -/
structure Safe (ram : Bytes) (pc credit : Nat) (x : XSt) : Prop where
  ready : Ready ServicePilotWitnessElf.pilot .a x.m
  text : ServiceResidentCalls.Fetch resident ram x
  pending : ∃ op len, decodeAt (bytes x) pc = some (op,len) ∧
    0x200030 ≤ pc ∧ 0 < len ∧ pc+len ≤ 0x2001a2
  protectedOperand : ∀ {op len}, decodeAt (bytes x) pc = some (op,len) →
    ∀ {wr v width}, attempt x op = some (wr,v,width) → Private x wr v width
  inactive : ServicePilotTickPoint.Inactive x
  clear : ∀ tag, tag ≠ 0 → x.m.tlb tag = fun _ => none
  key : x.m.pkru = 0
  budget : x.m.mem (BootPair.token false + 40) = credit

theorem safe (m : Bytes) (loc : Located cl a) : Safe ram a.pc a.credit (put m a.cpu) := by
  obtain ⟨pending, operand⟩ := access m loc
  obtain ⟨idle, clear, key⟩ := inactive m loc
  have rd := loc.timer.ready
  exact ⟨ready m rd, live_text m rd loc.fetch, pending, operand, idle, clear, key,
    (inside m a.cpu.m.mem (a := BootPair.token false + 40) (by unfold reserved; decide)).trans loc.timer.budget⟩

#print axioms safe
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
