import FormLang.Architecture.ServiceResidentFabricCover

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

variable {ram cpu plan x ie st d n v u}

theorem enter_reached (boot : Startup.Run ram cpu plan x)
    (a : Nonce.launch x ie st d n = some v) : Reached x ie st d (enter v) := by
  have path := Nonce.reached boot a
  cases v with
  | prior | refusal => exact .prior a path
  | intake p s =>
    rw [enter]
    split
    · next pc =>
      refine .header ?_ ?_ (remaining boot a pc)
      · change s.pc ≠ 0x1003da; rw [pc]; decide
      · exact (Nonce.frame boot a).fixed
    · exact .prior a path

theorem prior_next (boot : Startup.Run ram cpu plan x)
    (a : Nonce.launch x ie st d n = some v)
    (r : stepAt x ie st d (.prior v) = some u) : Reached x ie st d u := by
  rw [stepAt] at r
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp r
  apply enter_reached (n := n+1) boot
  unfold Nonce.launch at a ⊢
  rw [Nonce.runAt_add,a]
  change Nonce.runAt x ie st d 1 v = some w
  rw [Nonce.runAt,h]
  rfl

#print axioms enter_reached
#print axioms prior_next

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
