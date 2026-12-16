import FormLang.Architecture.ServiceResidentFabricEnter
import FormLang.Architecture.ServiceResidentFabricHeader
import FormLang.Architecture.ServiceResidentFabricFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

variable {ram cpu plan} {x : XSt} {ie : Bool} {st d : Status} {v u : State}

theorem Reached.next (h : Reached x ie st d v) (boot : Startup.Run ram cpu plan x)
    (r : stepAt x ie st d v = some u) : Reached x ie st d u := by
  cases h with
  | prior a _ => exact prior_next boot a r
  | refusal f p => exact wiping_next f p r
  | header _ f p =>
    rw [stepAt] at r
    obtain ⟨t,one,rfl⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨permit,next⟩ := p.next one
    exact hand_reached (f.next permit one) next

theorem reached {n} (boot : Startup.Run ram cpu plan x)
    (path : launch x ie st d n = some v) : Reached x ie st d v := by
  unfold launch at path
  suffices ∀ s, Reached x ie st d s → runAt x ie st d n s = some v → Reached x ie st d v from
    this _ (.prior (n := 0) rfl (.setup (n := 0) rfl)) path
  clear path
  induction n with
  | zero =>
    intro s h r
    rw [runAt, Option.some.injEq] at r
    exact r ▸ h
  | succ n ih =>
    intro s h r
    rw [runAt] at r
    cases e : stepAt x ie st d s with
    | none => rw [e] at r; contradiction
    | some t =>
      rw [e] at r
      exact ih t (h.next boot e) r

#print axioms Reached.next
#print axioms reached

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
