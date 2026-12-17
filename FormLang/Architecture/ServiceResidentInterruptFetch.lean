import FormLang.Architecture.ServiceResidentFence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickReplay (Segment Match)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {c next z o g x y : XSt} {b n k pc budget : Nat}

theorem pending (cl : SafeCall ram s c q next b u z o n)
    (seg : Segment (entryState s c q u) pc y k) :
    (∃ op len, ServicePilotLoadedText.decodeAt (bytes y) pc = some (op,len) ∧
      0x200030 ≤ pc ∧ 0 < len ∧ pc+len ≤ 0x2001a2) ∧
    ∀ {op len}, ServicePilotLoadedText.decodeAt (bytes y) pc = some (op,len) →
      ∀ {wr a width}, attempt y op = some (wr,a,width) → Private y wr a width := by
  obtain ⟨op,len,d,lo,pos,hi,-⟩ := (cl.decoded.run.every_prefix seg).next
  refine ⟨⟨op,len,d,lo,pos,hi⟩, ?_⟩
  intro i l dec wr a width access
  exact ((cl.every seg).operand dec).safe access

theorem cached (h : Match ram q g budget pc y x k) :
    ∀ {op len}, ServicePilotLoadedText.decodeAt (bytes x) pc = some (op,len) →
      ∀ {wr a width}, attempt x op = some (wr,a,width) → Private x wr a width := by
  intro op len dec wr a width access
  exact ((h.operand dec).2.2 access).safe

#print axioms pending
#print axioms cached
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
