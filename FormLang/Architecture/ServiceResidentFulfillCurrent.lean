import FormLang.Architecture.ServiceResidentFulfillSupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}
/-- Alignment only on addressable accounts. Values beyond slot 15 never
have to be supplied or installed. -/
structure Current (p : Port) (u : Sys.KResident.State) : Prop extends Conform.AtPort p u where
  held : ∀ i, i < 16 → p.bank i = bank u.accounts i

theorem Current.next {l code io bal} (here : Current p u)
    (leg : Turn ram x h f st d irq p rows k m (.next ⟨l,p.count+rows.length,bal,code,io⟩))
    (run : BatchRun ram x h f p.index p.count p.bank s st d b j y v rows (.next l code io)) :
    Current ⟨l,p.count+rows.length,bal,code,io⟩ (play u b).after := by
  obtain ⟨idx,count,_⟩ := Conform.advance run here.index here.count rfl
  obtain ⟨a,hist,after⟩ := leg.history here.held
  have start := Sys.KResident.play_history u b
  rw [← here.count] at start
  have last := Bootstrap.same_history start hist (Conform.entire run here.index rfl)
  refine ⟨⟨idx,count⟩,?_⟩
  rw [last.2.2]
  exact (after _ rfl).2

theorem initial {l code io bal account}
    (run : BatchRun ram x h f 15 0 (bank h.accounts) s st d b j y v rows (.next l code io))
    (hist : Sys.KResident.History 0 (bank h.accounts) (rows.map Row.entry) rows.length account)
    (same : ∀ i, i < 16 → bal i = account i) :
    Current ⟨l,rows.length,bal,code,io⟩ (play h.start b).after := by
  obtain ⟨idx,count,_⟩ := Conform.advance (u := h.start) run rfl rfl rfl
  rw [Nat.zero_add] at count
  have last := Bootstrap.same_history (Sys.KResident.play_history h.start b) hist
    (Conform.entire run rfl rfl)
  refine ⟨⟨idx,count⟩,?_⟩
  rw [last.2.2]
  exact same

#print axioms Current
#print axioms Current.next
#print axioms initial

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
