import FormLang.Architecture.ServiceResidentFenceService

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

theorem Outside.symm (a : Outside x y) : Outside y x := fun p off => (a p off).symm

/-- At every recorded service boundary the same exterior is still visible.
This includes the staged callee (or skipped service) as well as the returned
CPU. It does not identify their scratch memory or their registers. -/
structure Protected (x : XSt) (a : Report) : Prop where
  guard : Outside x a.guard
  parsed : Outside x a.parsed
  charged : Outside x a.charged
  target : Outside x a.target.cpu
  result : Outside x a.result
  pub : Outside x a.pub

theorem Protected.lift (h : Outside x y) (w : Protected y a) : Protected x a :=
  ⟨h.trans w.guard, h.trans w.parsed, h.trans w.charged,
    h.trans w.target, h.trans w.result, h.trans w.pub⟩

private theorem guard (c : Gate.Accepted y x i) : Outside x y := by
  obtain ⟨lt, _, mem, _⟩ := c.cleared
  intro p off
  unfold reserved at off
  rw [mem]
  unfold X86.upd
  split <;> first | rfl | omega

private theorem target (job : Work ram f nonce n x e a) : Outside a.charged a.target.cpu := by
  by_cases paid : ∃ q, Issue.choice x e = .run q
  · obtain ⟨q, eq⟩ := paid
    have hand := (job.transfer.invoke q eq).2.call
    intro p off
    unfold reserved at off
    by_cases lo : p < 0x100000
    · exact hand.below p (by omega)
    · exact hand.frame p (by omega) (.inr (by omega))
  · rw [(job.transfer.skipped paid).1]
    exact Outside.refl _

theorem work (job : Work ram f nonce n x e a) : Protected x a := by
  have d := job.settled
  have charge : Outside x a.charged := by
    intro p off
    unfold reserved at off
    exact (d.issue.mirror p (by omega) (by omega)).trans
      (Admission.frame x d.issue.parsed.row.owner p (by omega))
  have result := charge.trans (invoked d.service)
  refine ⟨guard job.transfer.selected, Outside.same d.issue.parsed.result.path.frame.mem,
    charge, charge.trans (target job), result, ?_⟩
  intro p off
  rw [job.publish.memory]
  unfold reserved at off
  exact (d.output.frame p (by omega)).trans
    ((d.clearSlot.keep.frame p (by omega)).trans (result p off))

#print axioms Protected.lift
#print axioms work

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
