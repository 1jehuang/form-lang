import FormLang.Architecture.ServiceResidentAdvanceRelate
import FormLang.Architecture.ServiceResidentAdvanceBounds

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

/-- Immediate local tapes preserve both histories before publication. -/
theorem Visit.fast (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) :
    ∃ u w s y, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w (773+ticks c gs) (.scan s (finish gs y)) ∧
      s.reads = a.first+52 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,s,prior,data,ack,cursors⟩ :=
    Refusal.immediate r.anchor r.receipt.sent.origin st d a.first (Echo.cursor a) a.out
  obtain ⟨y,path⟩ := r.accepted ack
  exact ⟨u,w,s,y,prior,data,path,cursors⟩

/-- Both upper endpoints use one status tape in the resident projection. -/
theorem Visit.sharp (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) :
    ∃ u good bad s y base, (∀ q, q < a.first → u q = st q) ∧
      (∀ q, q < Echo.cursor a → good q = d q ∧ bad q = d q) ∧
      Cycle r u good (416000384+ticks c gs) (.scan s (finish gs y)) ∧
      Cycle r u bad 416020912 (.wire (.post (.scrub base (Done.last base false)))) ∧
      s.reads = a.first+52000000 ∧ base.reads = a.first+52000000 ∧
      s.rx = Echo.cursor a+17 ∧ base.rx = Echo.cursor a+17 := by
  obtain ⟨u,good,bad,s,base,prior,data,ack,reject,cursors⟩ :=
    Refusal.sharp r.anchor r.receipt.sent.origin st d a.first (Echo.cursor a) a.out
  obtain ⟨y,path⟩ := r.accepted ack
  exact ⟨u,good,bad,s,y,base,prior,data,path,.refused reject,cursors⟩

#print axioms Visit.fast
#print axioms Visit.sharp

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
