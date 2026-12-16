import FormLang.Architecture.ServiceResidentFabricOutcome
import FormLang.Architecture.ServiceResidentFabricSuffix
import FormLang.Architecture.ServiceResidentEnrollDelayed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open Sys.KResident (Header)
open ServiceResident.Raw (Tag)

/-- A completed mixed run either refused this opening, or reached the
first intake instruction. A rejection in a later round is not an opening
refusal. In the latter case the controller is installed on the live RAM. -/
def Output (ram : Bytes) (x : XSt) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (tag : Tag) (q : List Pulse) (u : State) : Prop :=
  (tag = .rejected ∧ ticks q ≤ 2288023933 ∧ reads u = j ∧
    cursor u = (Traffic.stream false ops).length ∧ u.sent = Traffic.stream true ops ∧
    Refusal x q u) ∨
  ∃ h v rest, Started ram x st d h v ∧ v.reads ≤ j ∧ ops = opening h ++ rest ∧
    Traffic.Walk st 0 (opening h) v.reads true (opening h) ∧ ticks q = price v.reads h ∧
    u = .header (overlay (Nonce.Shared.traffic x q).1 v) ∧
    Installed ram x h (overlay (Nonce.Shared.traffic x q).1 v)

variable {ram cpu plan x ie st d q u rs j ops tag}

theorem output (boot : Startup.Run ram cpu plan x) (link : Enroll.Linked ram x st d j ops tag)
    (ok : execute x ie st d q = some (u,rs)) (done : Done u) : Output ram x st d j ops tag q u := by
  obtain ⟨v,c⟩ := cut boot ok
  rcases link with ⟨n,t,bad⟩ | ⟨h,s,rest,a,le,eq,w⟩
  · obtain ⟨time,rfl⟩ := c.last done (bad.clock ie)
    obtain ⟨polls,rx,tx,_⟩ := c.pending
    exact .inl ⟨bad.refused,time.symm ▸ bad.limit,polls.trans bad.polls,
      rx.trans bad.consumed,tx.trans bad.emitted,refused boot c done bad⟩
  · obtain ⟨time,rfl⟩ := c.last done (a.clock ie)
    exact .inr ⟨h,s,rest,a,le,eq,w,time,c.state,installed a.installed (traffic_ready boot q)⟩

/-- One CPU deadline for the opening, fixed before the schedule or
interrupt flag is chosen. No prediction of successful reads is needed. -/
theorem deadline (boot : Startup.Run ram cpu plan x) (link : Enroll.Linked ram x st d j ops tag) :
    ∃ n t, n ≤ 2288023933 ∧ ∀ ie, Limit x ie st d n t := by
  rcases link with ⟨n,t,a⟩ | ⟨h,v,_,a,_⟩
  · exact ⟨n,t,a.limit,fun ie => limit boot (a.clock ie)⟩
  · exact ⟨_,_,Nat.le_trans a.maximum (by decide),fun ie => limit boot (a.clock ie)⟩

#print axioms output
#print axioms deadline

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
