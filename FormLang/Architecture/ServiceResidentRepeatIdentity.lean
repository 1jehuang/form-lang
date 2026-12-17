import FormLang.Architecture.ServiceResidentRepeatHandoff

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

theorem Handoff.unique {v' o'} (p : Handoff (h := h) r u w irq m v o)
    (q : Handoff (h := h) r u w irq j v' o') :
    m = j ∧ v = v' ∧ o.span = o'.span ∧ o.finish = o'.finish ∧
    o.sel = o'.sel ∧ o.call.probes = o'.call.probes := by
  obtain ⟨clock, state⟩ := p.call.unique q.call
  cases state
  obtain ⟨_,_,_,_,_,_,_,left⟩ := p
  obtain ⟨_,_,_,_,_,_,_,right⟩ := q
  obtain ⟨run,stop⟩ := left.execute false u w irq
  obtain ⟨other,done⟩ := right.execute false u w irq
  have span := (exact_time other done o.span).2.1.mp ⟨_,run,stop⟩
  rw [span] at run
  refine ⟨clock,rfl,span,Option.some.inj (run.symm.trans other),?_⟩
  have path := (Repeat.native left.loaded left.pick).2.path
  have path' := (Repeat.native right.loaded right.pick).2.path
  rw [← cache left.loaded.scan] at path
  rw [← cache right.loaded.scan] at path'
  obtain ⟨elapsed,gate⟩ := Advance.unique path (Or.inr rfl) path' (Or.inr rfl)
  exact ⟨by injection gate with eq; injection eq, by omega⟩

#print axioms Handoff.unique
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
