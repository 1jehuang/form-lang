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

/-- This intermediate result does not require any premise about the
representation of the argument. Use it first to derive that representation. -/
private theorem raw (ok : LinuxSeed.verify bs = true)
    (ord : Ordered h (ports bs fuel) (h 12000) (run h (ports bs fuel)).seen es)
    (tests : audit bs fuel h = true) (hit : e ∈ es) (guest : GuestCommand e) :
    ∃ g r, Return bs fuel e.command g r ∧ Guest e.before g ∧
      Guest e.after (view r.window r.final).mem ∧ Clean bs e.command r := by
  obtain ⟨j,g,dispatch,test⟩ := reached ord tests hit guest
  obtain ⟨r,eval,checked⟩ := clear_iff.mp test
  refine ⟨g,r,(invoke_iff ok).mp eval,dispatch.input,?_,checked⟩
  rw [dispatch.after,ports,eval]
  exact HostedProof.guest_overlay _ _

theorem replies (ok : LinuxSeed.verify bs = true)
    (ord : Ordered h (ports bs fuel) (h 12000) (run h (ports bs fuel)).seen es)
    (tests : audit bs fuel h = true) : HostPort.Replies es := by
  intro ev hit before
  cases ord.ops _ hit with
  | print p => rwa [p.after]
  | reset p =>
    intro i hi
    rw [p.after,HostedProof.overlay]
    split
    · decide
    exact before i hi
  | invoke cmd kept =>
    obtain ⟨_,r,_,_,words,_⟩ := raw ok ord tests hit cmd
    intro i hi
    by_cases lo : i < 16777216
    · rw [kept _ lo]; exact before i hi
    obtain ⟨k,hk,rfl⟩ : ∃ k, k < 16777216 ∧ i = 16777216+k := ⟨i-16777216,by omega,by omega⟩
    rw [words k hk]
    exact r.window.word_lt (.ram hk) _

theorem simulate (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (fit : HostPort.Fits (n := 22) ⟨regs,h⟩) (v : Visit h (ports bs fuel) regs s es)
    (hit : e ∈ es) (guest : GuestCommand e) : ∃ r, Simulated bs fuel e r := by
  have bounded := v.path.requests fit (replies ok v.done.ordered tests) e hit
  obtain ⟨g,r,ret,src,dst,checked⟩ := raw ok v.done.ordered tests hit guest
  refine ⟨r,⟨?_,?_,ret.slot,ret.steps,dst⟩,?_,ret.count,checked⟩
  · rw [ret.bank,ret.input]; exact entry _
  · rw [ret.bank,ret.input]
    intro i hi
    rw [word _ hi,← src i hi,Nat.mod_eq_of_lt (bounded _ (by omega))]
  · unfold HostPort.Invoke.Fresh
    rw [ret.bank,ret.input]
    exact fresh _

end FormLang.Stage2.ProofDriver.Budget
