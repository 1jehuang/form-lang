import FormLang.Architecture.ServiceResidentRelayFactor
import FormLang.Architecture.ServiceResidentRelayFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private theorem matchEnd {ram c plan x ie st d f n v} (boot : Startup.Run ram c plan x)
    (atEnd : launch x ie st d f n = some v) (done : Terminal v) :
    (∃ k t, k ≤ n ∧ Done.launch x ie st d f k = some (.active t) ∧ t.pc = 0x11e4c0) ∨
    (Done.launch x ie st d f n = some v ∧ Done.Terminal v ∧ ¬∃ s, v = .active s) := by
  classical
  apply Classical.or_iff_not_imp_left.mpr
  intro absent
  have prefixes : ∀ k, k ≤ n → ∃ u, Done.launch x ie st d f k = some u := by
    intro k le
    induction k with
    | zero => exact ⟨_, rfl⟩
    | succ k ih =>
      have bound := Nat.le_of_succ_le le
      obtain ⟨u, path⟩ := ih bound
      have off : ∀ s, u = .active s → s.pc ≠ 0x11e4c0 := by
        rintro s rfl pc
        exact absent ⟨k,s,bound,path,pc⟩
      obtain ⟨w, run, _⟩ := (first atEnd done).2.2 (k+1) le
      have pre := initial boot path
      unfold launch at pre
      rw [cpu_add, pre, Option.bind_some, cpu, initial_step boot path off] at run
      refine ⟨w, ?_⟩
      unfold Done.launch at path ⊢
      rw [Done.runAt_add, path, Option.bind_some, Done.runAt]
      exact run
  obtain ⟨u,path⟩ := prefixes n (Nat.le_refl _)
  have eq := Option.some.inj ((initial boot path).symm.trans atEnd)
  subst u
  refine ⟨path, ?_⟩
  cases Done.Bus.reached boot path with
  | before | scrub => exact ⟨done, by simp⟩
  | @active _ _ _ _ t a p live _ =>
    exfalso
    change t.pc = 0x11ec40 at done
    rcases Done.Bus.covered a p with exit | mask | tx | park
    · exact absent ⟨n,t,Nat.le_refl _,path,exit.resolve_left live⟩
    · have hi := mask.hi
      omega
    · have code := tx.code
      unfold Done.Site at code
      omega
    · rw [park.pc] at done; contradiction

theorem prior {ram c plan x ie st d f n v} (boot : Startup.Run ram c plan x)
    (atEnd : launch x ie st d f n = some v) (done : Terminal v) :
    ∃ k t, k ≤ n ∧ Done.launch x ie st d f k = some t ∧ Done.Terminal t := by
  rcases matchEnd boot atEnd done with ⟨k,t,le,path,pc⟩ | ⟨path,out,_⟩
  · exact ⟨k,.active t,le,path,pc⟩
  · exact ⟨n,v,Nat.le_refl _,path,out⟩

theorem prior_probe {ram c plan x ie st d f n v} (boot : Startup.Run ram c plan x)
    (atEnd : launch x ie st d f n = some v) (done : Terminal v) (probe : ∃ s, v = .active s) :
    ∃ k t, k ≤ n ∧ Done.launch x ie st d f k = some (.active t) ∧ t.pc = 0x11e4c0 := by
  exact (matchEnd boot atEnd done).resolve_right fun h => h.2.2 probe

#print axioms prior
#print axioms prior_probe
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
