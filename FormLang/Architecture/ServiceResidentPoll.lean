import FormLang.Architecture.ServiceResidentPollPath
import FormLang.Architecture.ServiceResidentAbortWork
import FormLang.Architecture.ServiceResidentPollControls

/-! Exact outcomes for the resident port schedule. Bootstrap does not
anticipate the header, workload, controller inputs or line status. The
RX byte of each successful transfer is the one in the valid offer. A
sample is a *completed* port access, not a bound on device latency. -/
namespace FormLang.Architecture.ServiceResident.ResidentPoll
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)

variable {ram : BootByteWalk.Bytes} {x : XSt} {f : Controller.Inputs} {h : Header}
  {bs : List Batch} {status : Status} {j : Nat} {xs : List Op}

theorem Outcome.failure_iff (a : Outcome ram x f h bs status) :
    Walk status 0 (Traffic.schedule h bs) j false xs ↔ Fault ram x f h bs status j xs := by
  refine ⟨fun run => ?_, fun bad => bad.closed.1.run⟩
  rcases a with wait | ⟨_,_,bad⟩ | ⟨_,done⟩
  · exact False.elim (wait.never _ _ _ run)
  · obtain ⟨rfl,_,rfl⟩ := run.unique bad.closed.1.run
    exact bad
  · cases (run.unique done.walk).2.1

theorem Outcome.success_iff (a : Outcome ram x f h bs status) :
    Walk status 0 (Traffic.schedule h bs) j true xs ↔
      xs = Traffic.schedule h bs ∧ Complete ram x f h bs status j := by
  constructor
  · intro run
    rcases a with wait | ⟨_,_,bad⟩ | ⟨_,done⟩
    · exact False.elim (wait.never _ _ _ run)
    · cases (run.unique bad.closed.1.run).2.1
    · obtain ⟨rfl,_,eq⟩ := run.unique done.walk
      exact ⟨eq,done⟩
  · rintro ⟨rfl,done⟩
    exact done.walk

theorem Outcome.waiting_iff (a : Outcome ram x f h bs status) :
    (∀ j pass xs, ¬ Walk status 0 (Traffic.schedule h bs) j pass xs) ↔
      Waiting ram x f h bs status := by
  refine ⟨fun never => ?_, Waiting.never⟩
  rcases a with wait | ⟨_,_,bad⟩ | ⟨_,done⟩
  · exact wait
  · exact False.elim (never _ _ _ bad.closed.1.run)
  · exact False.elim (never _ _ _ done.walk)

structure Checked (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (bs : List Batch) (status : Status) : Prop where
  outcome : Outcome ram x f h bs status
  meter : ∀ {j pass xs}, Walk status 0 (Traffic.schedule h bs) j pass xs →
    ∃ idle fixed, Abort.Split status 0 (Traffic.schedule h bs) j pass xs idle fixed ∧
      j = idle + fixed ∧ fixed ≤ (299 + 5165 * bs.length) * 1000000

/-- The failed port, interrupted stage and failure wipe all belong to
this walk. No successful session, drain or subsequent port is assumed. -/
theorem Checked.recover (c : Checked ram x f h bs status)
    (run : Walk status 0 (Traffic.schedule h bs) j false xs) :
    Fault ram x f h bs status j xs ∧ Refusal status 0 (Traffic.schedule h bs) j xs ∧
    ∃ w, Abort.Rejected x w := by
  have bad := c.outcome.failure_iff.mp run
  exact ⟨bad,bad.closed⟩

/-- One boot, followed by any finite valid offer at arbitrary line status.
The logical session below supplies only the static length bound. -/
theorem execute (ram : BootByteWalk.Bytes) (initial : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram initial plan x ∧
      ∀ {h : Header} {bs : List Batch}, h.Valid → Offers h 0 bs →
      ∀ f status, Checked ram x f h bs status := by
  obtain ⟨x,boot⟩ := Startup.boot ram initial plan
  refine ⟨x,boot,?_⟩
  intro h bs valid ok f status
  obtain ⟨_,_,_,_,wire⟩ := Offers.session valid ok
  exact ⟨classify boot.armed valid ok f status, fun run => Abort.session_cost wire run⟩

/-- All cuts can be reached with an immediately-ready prefix. Even if
both ready bits are set, a simultaneous error refuses the transfer. With
silence instead, exactly the low-mask cut remains online. -/
theorem controls (checked : ∀ s, Checked ram x f h bs s)
    {front rest : List Op} {op : Op} (eq : Traffic.schedule h bs = front ++ op :: rest) :
    (Fault ram x f h bs (cut front.length 0x3f) (front.length+1) front ∧
      ∃ w, Abort.Rejected x w) ∧
    (if op.waits then Waiting ram x f h bs (cut front.length 0)
     else Fault ram x f h bs (cut front.length 0) (front.length+1000000) front ∧
       ∃ w, Abort.Rejected x w) := by
  constructor
  · have run := error_cut front op rest
    rw [← eq] at run
    obtain ⟨bad,_,ret⟩ := (checked _).recover run
    exact ⟨bad,ret⟩
  · split
    · rename_i wait
      apply (checked _).outcome.waiting_iff.mp
      rw [eq]
      cases op with
      | idle a => exact idle_cut _ a _
      | tx _ | rx _ => cases wait
    · rename_i fixed
      have run := silence_cut front op rest (Bool.eq_false_iff.mpr fixed)
      rw [← eq] at run
      obtain ⟨bad,_,ret⟩ := (checked _).recover run
      exact ⟨bad,ret⟩

#print axioms controls
#print axioms Outcome.failure_iff
#print axioms Outcome.success_iff
#print axioms Outcome.waiting_iff
#print axioms Checked.recover
#print axioms execute
end FormLang.Architecture.ServiceResident.ResidentPoll
