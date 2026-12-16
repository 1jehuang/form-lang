import FormLang.Architecture.ServiceResidentInterleaveLimit
import FormLang.Architecture.ServiceResidentInterleaveStall
import FormLang.Architecture.ServiceResidentInterleavePrepared
import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x st d f ie h s n t}

/-- A terminal state of the projected prefix is either a real cleanup
OUT or entry to nonempty search with a prepared controller. -/
def Endpoint (ram : Bytes) (x : XSt) (t : State) : Prop :=
  (∃ ok, output x t = some (0xf4, Scrub.codeFor ok)) ∨
  ∃ h v, t = .active v ∧ v.pc = 0x11e4c0 ∧ Enroll.Prepared ram x h v

private theorem returned {ok} (e : End x st d f s n t ok) : Endpoint ram x (finalState t) := by
  have flag : decide (t.ax = 1) = ok := by rw [e.result]; cases ok <;> rfl
  rw [finalState, ite_eq_left e.pc, flag]
  exact .inl ⟨ok, e.out⟩

private theorem decided (p : Decision ram x h st d f s n t) : Endpoint ram x (finalState t) := by
  cases p with
  | refused _ _ r => exact returned r
  | stop _ _ r => exact returned r.toEnd
  | search _ _ pc ready =>
    have ne : t.pc ≠ 0x1003da := by rw [pc]; decide
    exact .inr ⟨_, t, ite_eq_right ne, pc, ready⟩

/-- The same classification applies to every placement of device work.
In particular a missing wake is not a completed termination. -/
def Trajectory (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : Prop :=
  (∀ q, ∃ u rs, execute x ie st d f q = some (u,rs) ∧ ¬ Terminal u) ∨
  (∃ k t, ∀ q, (execute x ie st d f q ≠ none ↔ ticks q ≤ k) ∧
    (ticks q = k → execute x ie st d f q = some (merge (Nonce.Shared.traffic x q) (.active t))) ∧
    ∀ u rs, execute x ie st d f q = some (u,rs) → ¬ Terminal u) ∨
  ∃ k t, Limit x ie st d f k t ∧ Endpoint ram x t

theorem paths {j ops tag} (boot : Startup.Run ram cpu plan x)
    (linked : Done.Linked ram x st d j ops tag) (ie : Bool) (f : Mask.Supply) :
    Trajectory ram x ie st d f := by
  rcases linked with ⟨n,t,bad,endAt⟩ | ⟨h,s,_,a,_,_,_,_,all⟩
  · obtain ⟨w,v,clean,out,_⟩ := bad.observed
    refine .inr (.inr ⟨_,_,limit boot (endAt ie f),.inl ⟨false,?_⟩⟩)
    rw [output,clean]; exact out
  rcases all f with ⟨p,_⟩ | ⟨n,t,p,_⟩ | ⟨n,t,r,_,endAt⟩
  · exact .inl (forever boot a p)
  · exact .inr (.inl ⟨_,_,stuck boot a p⟩)
  · exact .inr (.inr ⟨_,_,limit boot (endAt ie),decided r⟩)

#print axioms Endpoint
#print axioms Trajectory
#print axioms paths

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
