import FormLang.Stage2.ProofBudgetRun
import FormLang.Stage2.ProofBudgetReach
import FormLang.Stage2.HostPortGuestReplay

/-!
# Replaying the reached slots from the seed and one instruction bound

The driver receives only the memory of a physical guest return. The dummy
branch for an interrupted invocation totalizes the port function, but
cannot contribute to an audited walk. The independent arithmetic monitor
never tests a verdict or guesses how many jobs will be reached.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open LinuxSeed (guestWords guestBase address imageBase)
open LinuxExec (State Entry Steps view returnIP arena bank)
open LinuxExec.Staging (window initial stack phys ps)
open HostedProof (Event GuestCommand Dispatch Guest Nested Clean Calls Ordered)
open ProofJobs (Job)
open ProofGate.Port (Visit Registers)
variable {bs : Bytes} {fuel left n ip cmd : Nat} {x y : State} {m : RAM} {r : Invocation}
variable {e : Event} {es : List Event} {h : RAM} {regs : Registers} {s : HostedProof.St}

/-- The job tag is deliberately not an argument to the machine. -/
def ports (bs : Bytes) (fuel : Nat) : Ports := fun _ c g =>
  match invoke bs fuel c g with
  | some v => (view v.window v.final).mem
  | none => fun _ => 0

def clear (bs : Bytes) (fuel cmd : Nat) (m : RAM) :=
  (invoke bs fuel cmd m).any (HostedProof.clear bs cmd)

def audit (bs : Bytes) (fuel : Nat) (h : RAM) : Bool :=
  let io := ports bs fuel
  (run h io).seen.all fun j =>
    clear bs fuel (parser j.kind) (parserInput h j) &&
    (precheck h io j != 0 || clear bs fuel (parser j.kind+1) (restore h (frame h io j)))

theorem clear_iff : clear bs fuel cmd m = true ↔
    ∃ r, invoke bs fuel cmd m = some r ∧ Clean bs cmd r := by
  unfold clear Clean
  cases invoke bs fuel cmd m <;> simp

/-- Every event in the guest range, including a rejection, has a unique
input to simulate: the whole argument, not just a response header. -/
structure Simulated (bs : Bytes) (fuel : Nat) (e : Event) (r : Invocation) : Prop where
  call : Nested bs e r
  fresh : HostPort.Invoke.Fresh r
  limit : r.count ≤ fuel
  monitored : Clean bs e.command r

private theorem evaluated {j : Job} (req : Dispatch cmd m (ports bs fuel j cmd m) e)
    (test : clear bs fuel cmd m = true) : ∃ g, Dispatch e.command g (ports bs fuel j e.command g) e ∧
      clear bs fuel e.command g = true := by
  rw [req.command]
  exact ⟨m,req,test⟩

theorem reached (ord : Ordered h (ports bs fuel) (h 12000) (run h (ports bs fuel)).seen es)
    (tests : audit bs fuel h = true) (hit : e ∈ es) (guest : GuestCommand e) :
    ∃ j g, Dispatch e.command g (ports bs fuel j e.command g) e ∧ clear bs fuel e.command g = true := by
  obtain ⟨j,mem,called⟩ := ord.dispatch hit guest
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests _ mem)
  refine ⟨j,?_⟩
  rcases called with parse|⟨allowed,check⟩
  · exact evaluated parse both.1
  exact evaluated check (by simpa only [allowed,bne_self_eq_false,Bool.false_or] using both.2)

private theorem overlay_reply {g : RAM} (after : e.after = HostedProof.overlay e.before g)
    (words : ∀ k, k < 16777216 → g k < 2^64) (before : HostPort.Bounded e.before) :
    HostPort.Bounded e.after := by
  intro i hi
  rw [after,HostedProof.overlay]
  split
  · exact words _ (by omega)
  exact before _ hi

private theorem dispatch_reply {j : Job} (req : Dispatch cmd m (ports bs fuel j cmd m) e)
    (before : HostPort.Bounded e.before) : HostPort.Bounded e.after := by
  refine overlay_reply req.after ?_ before
  intro k hk
  unfold ports
  cases invoke bs fuel cmd m with
  | none => exact (by decide : 0 < 2^64)
  | some r => exact r.window.word_lt (.ram hk) _

/-- A word bound for lowering the logical caller, not a return certificate.
Even when a guest fails to return within the budget, its dummy reply fits. -/
theorem logical_replies {a : Nat} {js : List Job} (ord : Ordered h (ports bs fuel) a js es) :
    HostPort.Replies es := by
  intro ev hit before
  cases ord.ops _ hit with
  | print p => rwa [p.after]
  | reset p => exact overlay_reply p.after (fun _ _ => by decide) before
  | invoke cmd _ =>
    obtain ⟨j,_,called⟩ := ord.dispatch hit cmd
    rcases called with parse|⟨_,check⟩
    · exact dispatch_reply parse before
    exact dispatch_reply check before

/-- The previous audited interface, now a specialization of `logical_replies`. -/
theorem replies : (ok : LinuxSeed.verify bs = true) →
    (ord : Ordered h (ports bs fuel) (h 12000) (run h (ports bs fuel)).seen es) →
    (tests : audit bs fuel h = true) → HostPort.Replies es :=
  fun _ ord _ => logical_replies ord

/-- Only the selected call must pass the monitor. Its bounded caller image
ensures that staging the input does not truncate any argument word. -/
theorem simulate_dispatch {j : Job} (ok : LinuxSeed.verify bs = true)
    (bounded : HostPort.Bounded e.before)
    (dispatch : Dispatch e.command m (ports bs fuel j e.command m) e)
    (test : clear bs fuel e.command m = true) : ∃ r, Simulated bs fuel e r := by
  obtain ⟨r,eval,checked⟩ := clear_iff.mp test
  have ret := (invoke_iff ok).mp eval
  refine ⟨r,⟨?_,?_,ret.slot,ret.steps,?_⟩,?_,ret.count,checked⟩
  · rw [ret.bank,ret.input]; exact entry _
  · rw [ret.bank,ret.input]
    intro i hi
    rw [word _ hi,← dispatch.input i hi,Nat.mod_eq_of_lt (bounded _ (by omega))]
  · rw [dispatch.after,ports,eval]
    exact HostedProof.guest_overlay _ _
  · unfold HostPort.Invoke.Fresh
    rw [ret.bank,ret.input]
    exact fresh _

theorem simulate (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (fit : HostPort.Fits (n := 22) ⟨regs,h⟩) (v : Visit h (ports bs fuel) regs s es)
    (hit : e ∈ es) (guest : GuestCommand e) : ∃ r, Simulated bs fuel e r := by
  obtain ⟨_,_,dispatch,test⟩ := reached v.done.ordered tests hit guest
  exact simulate_dispatch ok (v.path.requests fit (logical_replies v.done.ordered) e hit) dispatch test

end FormLang.Stage2.ProofDriver.Budget
