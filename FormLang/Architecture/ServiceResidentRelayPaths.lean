import FormLang.Architecture.ServiceResidentRelayEnd
import FormLang.Architecture.ServiceResidentRelayPrefix
import FormLang.Architecture.ServiceResidentRelayStuck

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
variable {ram c plan x ie st d f h s n t}

private theorem returned {ok} (e : Done.End x st d f s n t ok) :
    Done.Bus.output x (Done.finalState t) = some (0xf4,Scrub.codeFor ok) := by
  have flag : decide (t.ax = 1) = ok := by rw [e.result]; cases ok <;> rfl
  rw [Done.finalState, ite_eq_left e.pc, flag]
  exact e.out

/-- One schedule from the initial CALL. Quiet polling, a blocked wake, and a
finite run to either the first scheduler probe or a cleanup OUT are distinct. -/
def Trajectory (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) : Prop :=
  (∀ q, ∃ u rs, execute x ie st d f q = some (u,rs) ∧ ¬ Terminal u) ∨
  (∃ k v, ∀ q, (execute x ie st d f q ≠ none ↔ ticks q ≤ k) ∧
    (ticks q = k → execute x ie st d f q = some (Done.Bus.merge (Nonce.Shared.traffic x q) (.active v))) ∧
    ∀ u rs, execute x ie st d f q = some (u,rs) → ¬ Terminal u) ∨
  ∃ k v, End ram x ie st d f k v ∧ Limit x ie st d f k v

theorem paths {j ops tag} (boot : Startup.Run ram c plan x)
    (linked : Done.Linked ram x st d j ops tag) (ie : Bool) (f : Mask.Supply) :
    Trajectory ram x ie st d f := by
  have finish : ∀ {k v}, End ram x ie st d f k v → Trajectory ram x ie st d f :=
    fun e => .inr (.inr ⟨_,_,e,completed boot e⟩)
  rcases linked with ⟨_,_,bad,endAt⟩ | ⟨_,_,_,a,_,_,_,_,all⟩
  · obtain ⟨_,_,clean,out,_⟩ := bad.observed
    apply finish (.prior (ok := false) (endAt ie f) ?_)
    rw [Done.Bus.output,clean]; exact out
  rcases all f with ⟨p,_⟩ | ⟨_,_,p,_⟩ | ⟨_,v,r,_,endAt⟩
  · exact .inl (forever boot a p)
  · exact .inr (.inl ⟨_,_,stuck boot a p⟩)
  · cases r with
    | refused _ _ ret => exact finish (.prior (endAt ie) (returned ret))
    | stop _ _ reply => exact finish (.prior (endAt ie) (returned reply.toEnd))
    | search _ _ pc _ =>
      have ne : v.pc ≠ 0x1003da := by rw [pc]; decide
      have run := (endAt ie).actual
      rw [Done.finalState,ite_eq_right ne] at run
      obtain ⟨_,start⟩ := Submit.route_at (q := List.replicate _ .cpu) boot
        (by rw [count]; exact run) pc
      rcases start.route with ⟨_,_,_,_,o,load,_⟩ | ⟨_,_,_,bad,_⟩
      · exact finish (.probe start o load)
      · exact finish (.reject start bad)

/-- No receipt, first-ready, or interrupt availability hypothesis. -/
theorem total (boot : Startup.Run ram c plan x) (ie : Bool) (st d : Status)
    (f : Mask.Supply) : Trajectory ram x ie st d f := by
  obtain ⟨_, _, _, r⟩ := ServiceResident.Raw.run boot.armed
    (fun _ => ⟨plan.scratch, plan.flags, fun _ => .quiet⟩) st d 0 (by decide)
  have set := Prime.setup boot
  exact paths boot (Done.linked boot (Enroll.linked boot set r (Nonce.linked boot set r))) ie f

#print axioms Trajectory
#print axioms paths
#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
