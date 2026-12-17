import FormLang.Architecture.ServiceResidentFenceRow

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

theorem select_at {c} (p : Circulate.Selection first x y c) (lt : j < Circulate.cost first c) :
    ∃ q, Advance.run j (Circulate.start first x) = some q ∧ Outside x q.cpu := by
  obtain ⟨q, run, keep, _⟩ := p.cut lt
  refine ⟨q, run, Outside.trans ?_ (scan keep)⟩
  cases first with
  | false => exact Outside.refl _
  | true =>
    have check := (p.route.before (k := 0) (Nat.zero_lt_of_lt lt) rfl).2
    have save : Advance.Saves ((Scheduler.enter .probe x).r RSP - 8) :=
      (check (.push 3) rfl).1
    obtain ⟨z, ret, _⟩ := p.pick.call
    obtain ⟨_, w, native, _, rfl⟩ := ret.path
    have sp := ret.frame.sp
    change w.r RSP + 8 = x.r RSP at sp
    rw [native.sp] at sp
    unfold Advance.Saves at save
    have slot : 0x11af58 ≤ x.r RSP - 8 ∧ x.r RSP - 8 < 0x11af90 := by omega
    have hit := (Scheduler.warm x).stack _ slot.1 slot.2 true
    have mem := (BootCallSite.call_step (Scheduler.arguments .probe x)
      (Scheduler.Site.probe.pc + 5) hit).2.2.2.1
    intro a off
    unfold reserved at off
    change (Scheduler.enter .probe x).m.mem a = _
    unfold Scheduler.enter
    rw [mem, X86.upd]
    exact ite_eq_right (show a ≠ x.r RSP - 8 by omega)

theorem issue_at {row} (p : Attempt ram origin h f st d n bank es row) (ie : Bool)
    (irq : Mask.Supply) (le : j ≤ Repeat.toll row.sel row.entry) :
    ∃ q, Issue.drive j (Packet.entry row.sel) = some q ∧ Outside row.sel q.cpu := by
  obtain ⟨q, _, run, keep⟩ := p.issue_cut ie irq le
  refine ⟨q, run, fun a off => keep a ?_⟩
  have bound := p.scan.pick.slot
  rw [p.owner] at bound
  unfold reserved at off
  unfold Issue.Away
  omega

#print axioms select_at
#print axioms issue_at
end FormLang.Architecture.ServiceResidentWitnessElf.Fence
