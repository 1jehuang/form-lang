import FormLang.Architecture.ServiceResidentFenceRow
import FormLang.Architecture.ServiceResidentFenceIntake

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

/-- Compose from the actual ACK CPU. Refusal stops the induction, but
still contributes the last publication and its framed service. -/
theorem chain (p : Chain ram origin h f st d n bank es first x io rows out) :
    endOf x out ∧ ∀ r ∈ rows, Checkpoint x r := by
  induction p with
  | done _ _ vacant => exact ⟨scheduler vacant.frame, by simp⟩
  | full _ sel _ overflow ret =>
    have bad := (scheduler sel.pick.frame).trans (Outside.same overflow.memory)
    exact ⟨bad.trans (Outside.same ret.mem), by simp⟩
  | refused att _ =>
    have a := posted att
    exact ⟨a.wire, fun r mem => (List.mem_singleton.mp mem).symm ▸ a⟩
  | more att _ ih =>
    have a := posted att
    refine ⟨end_lift a.wire ih.1, fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ a
    · exact (ih.2 r tail).lift a.wire

theorem batch (p : BatchRun ram origin h f i n bank s st d b j t v rows out) :
    endOf (machine s) out ∧ ∀ r ∈ rows, Checkpoint (machine s) r := by
  have start := (loaded p.loaded).1
  obtain ⟨finish, all⟩ := chain p.path
  exact ⟨end_lift start finish, fun r mem => (all r mem).lift start⟩

#print axioms chain
#print axioms batch

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
