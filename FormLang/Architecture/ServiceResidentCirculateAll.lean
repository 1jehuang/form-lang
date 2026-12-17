import FormLang.Architecture.ServiceResidentCirculateTail
import FormLang.Architecture.ServiceResidentCirculateView
import FormLang.Architecture.ServiceResidentCirculateLocate
import FormLang.Architecture.ServiceResidentCirculateHistory
import FormLang.Architecture.ServiceResidentCirculateIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- Every cut of the batch bill, including its end. Each in-row cut is
indexed by the actual publication, incoming ledger and exact previous
ACK link. The last alternative covers only the remaining selector or
the terminal error. See 'disjoint' for non-overlap of the row intervals. -/
theorem Chain.cut (p : Chain ram origin h f u w n s es first x io rows out) (ie : Bool) (irq : Mask.Supply)
    {k : Nat} (le : k ≤ invoice rows out) :
    (∃ (i : Nat) (r : Row) (j : Nat), rows[i]? = some r ∧ k = ((rows.take i).map Row.price).sum + j ∧
      j < r.price ∧ (rows.take i).foldl follow (some ⟨first,x,io,s⟩) = some r.link ∧
      History n s (es.take i) (n+i) r.report.before ∧
      Attempt ram origin h f u w (n+i) r.report.before (es.drop (i+1)) r ∧
      Cut ram origin h (f (n+i)) ie u w irq r j) ∨
    (∃ j, k = (rows.map Row.price).sum + j ∧ j ≤ out.extra ∧
      TailCut origin ie u w irq (rows.foldl follow (some ⟨first,x,io,s⟩)) j out) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .inr ⟨out.extra,rfl,Nat.le_refl _,tail_cut p.ending ie irq (Nat.le_refl _)⟩
  rcases locate lt with ⟨i,r,j,ix,eq,price⟩ | ⟨j,eq,price⟩
  · obtain ⟨_,t,att⟩ := p.atIndex ix
    rw [← att.source] at att
    exact .inl ⟨i,r,j,ix,eq,price,p.link ix,(p.atBank ix).1,att,att.cut ie irq (Nat.le_of_lt price)⟩
  · exact .inr ⟨j,eq,Nat.le_of_lt price,tail_cut p.ending ie irq (Nat.le_of_lt price)⟩

#print axioms Chain.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
