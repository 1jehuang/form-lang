import FormLang.Architecture.ServiceResidentReclaimBoot

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- In the fixed 64-bit resident projection the reset image is intact before
    the first scheduler push. -/
theorem initial {ram cpu plan x ie st d f q v rs h b y inputs bs t u n j last rounds xs a k}
    (b0 : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active v,rs))
    (pick : Submit.Picked h b y v)
    (result : Issue.Result ram x inputs h b bs t u n st j y v last rounds xs a k) :
    Object (Enroll.machine y).m.mem := by
  obtain ⟨_,_,_,_,eq,_,_,call,_⟩ := pick.first
  have mem := congrArg (fun x : XSt => x.m.mem) call
  change (Enroll.machine v).m.mem = (Scheduler.enter .probe (Enroll.machine y)).m.mem at mem
  apply (boot b0 r).keep
  intro addr lt
  rw [mem]
  obtain ⟨round,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sw,_⟩ := result.path.path
  have steps := sw.steps
  generalize Controller.receipts _ _ _ = ops at steps
  generalize round.hits = calls at steps
  rw [eq] at steps
  cases steps with
  | hit _ p _ _ _ paid _ =>
    obtain ⟨_,_,delivery⟩ := paid.projected
    have sp := p.frame.sp.symm.trans delivery.before.sp
    exact ((Scheduler.entered .probe sp).keep addr (by unfold Scheduler.Private; omega)).symm

#print axioms initial
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
