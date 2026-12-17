import FormLang.Architecture.ServiceResidentFenceScanCut
import FormLang.Architecture.ServiceResidentFenceAnswer
import FormLang.Architecture.ServiceResidentFenceStage
import FormLang.Architecture.ServiceResidentFenceReset
import FormLang.Architecture.ServiceResidentFenceWireCut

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
/-- A real projection cut of a publication. Guest execution carries a
reference charge, not an instruction head for each unit of that charge;
we expose actual staging and reset instructions on either side. -/
inductive Sample (ram : BootByteWalk.Bytes) (origin : XSt) (ie : Bool)
    (st d : Status) (irq : Mask.Supply) (r : Row) : BootByteWalk.Bytes → Prop where
  | select {k u} (le : k ≤ Circulate.cost r.first r.call)
      (path : Advance.run k (Circulate.start r.first r.input) = some u) :
      Sample ram origin ie st d irq r (bytes u.cpu)
  | issue {k u} (le : k ≤ Repeat.toll r.sel r.entry)
      (path : Issue.drive k (Packet.entry r.sel) = some u) :
      Sample ram origin ie st d irq r (bytes u.cpu)
  | stage {k u dev req v t steps}
      (paid : Resume.Jump ram dev r.sel r.entry r.report req v t steps)
      (le : k ≤ ServiceResidentStage.cost req.code.length)
      (path : Transfer.run k (Transfer.entry r.report.charged) = some u) :
      Sample ram origin ie st d irq r (bytes u.cpu)
  | reset {k u dev req v t steps}
      (paid : Resume.Jump ram dev r.sel r.entry r.report req v t steps) (le : k ≤ 4126)
      (path : Reclaim.drive k ⟨0x11e713,ServiceResidentReset.prime v⟩ = some u) :
      Sample ram origin ie st d irq r (bytes u.cpu)
  | answer {k u} (le : k ≤ Resume.writing r.entry)
      (path : Answer.run k (Answer.entry r.entry.response r.report.result) = some u) :
      Sample ram origin ie st d irq r (bytes u.cpu)
  | wire {k ph y} (path : Resume.wire origin ie st d irq k (Resume.stop r.io r.report) = some ph)
      (seen : Refusal.view ph = some y) : Sample ram origin ie st d irq r (response ph y)

variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}
variable {row : Row} {mem : BootByteWalk.Bytes}

theorem Checkpoint.sample (c : Checkpoint x row) (a : Attempt ram origin h f st d n bank es row)
    (atCut : Sample ram origin ie st d irq row mem) : Alike (bytes x) mem := by
  cases atCut with
  | select le path =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · rw [eq, a.scan.route.path] at path
      cases path
      exact c.selected.byte
    · obtain ⟨u, run, outside⟩ := select_at a.scan lt
      rw [run] at path
      cases path
      exact (c.entry.trans outside).byte
  | issue le path =>
    obtain ⟨u, run, outside⟩ := issue_at a ie irq le
    rw [run] at path
    cases path
    exact (c.selected.trans outside).byte
  | stage paid le path =>
    obtain ⟨u, run, outside⟩ := stage_at paid _ le
    rw [run] at path
    cases path
    exact (c.service.charged.trans outside).byte
  | reset paid le path =>
    obtain ⟨u, run, outside⟩ := reset_at paid _ le
    rw [run] at path
    cases path
    exact (c.service.result.trans outside).byte
  | answer le path =>
    obtain ⟨u, run, outside⟩ := answer_at a.job _ le
    rw [run] at path
    cases path
    exact (c.selected.trans outside).byte
  | wire path seen =>
    obtain ⟨_, _, ⟨y, cut, _⟩, _⟩ := a.wire_at path
    rw [cut.seen] at seen
    cases seen
    exact c.service.pub.byte.trans (wire_at cut)

#print axioms Sample
#print axioms Checkpoint.sample

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
