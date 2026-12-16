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

theorem Cut.terminal_of_out {ram x ie st d f q u rs v} (a : Cut ram x ie st d f q u rs v)
    (out : Done.Bus.output x u ≠ none) : Terminal u := by
  apply a.done.mpr
  rw [a.state.state, Done.Bus.output_install] at out
  cases v with
  | active => exact False.elim (out rfl)
  | scrub => exact out
  | before t =>
    cases t with
    | refusal => exact out
    | header => exact False.elim (out rfl)
    | prior t =>
      cases t with
      | refusal => exact out
      | intake => exact False.elim (out rfl)
      | prior t =>
        cases t with
        | scrub => exact out
        | setup | serial => exact False.elim (out rfl)

/-- OUT at any unsplit prefix fixes the entire resident projection, including exterior traffic. -/
theorem Cut.cleared {ram c plan x ie st d f q u rs v} (a : Cut ram x ie st d f q u rs v)
    (boot : Startup.Run ram c plan x) (out : Done.Bus.output x u ≠ none) :
    memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u) := by
  have term := a.done.mp (a.terminal_of_out out)
  rw [a.state.state] at out ⊢
  cases a.phase with
  | @front n _ path _ =>
    have time : n = ticks q := (first a.path term).1 n |>.mp ⟨v, initial boot path, term⟩
    have run := Done.Bus.factor boot ie st d f q
    rw [← time, path, Option.map_some] at run
    obtain ⟨_, old⟩ := Done.Bus.cut boot run
    exact old.cleared boot out
  | row | back => exact False.elim (out rfl)
  | @wipe s w h =>
    rw [Done.Bus.output_install] at out
    have fixed := h.fixed boot
    have image := Done.Bus.memory_install boot h
    cases h with
    | scrub _ clear =>
      have wiped := clear.full out
      suffices eq : memory (install (Nonce.Shared.traffic x q).1 (.scrub s w)) =
          wipe resident (Nonce.Shared.traffic x q).1 by
        rw [eq]
        exact ⟨rfl, ServiceResidentWipe.cleared Return.wipeCode _⟩
      rw [image]
      funext i
      rw [ServiceResidentWipe.exact Return.wipeCode]
      unfold Nonce.Shared.blend
      by_cases hi : Written i
      · rw [ite_eq_left (safe_write hi), ite_eq_left hi]
        exact (congrFun wiped i).trans (by rw [ServiceResidentWipe.exact Return.wipeCode, ite_eq_left hi])
      rw [ite_eq_right hi]
      split
      · next safe => exact (fixed i hi).trans (invariant (Prime.pages boot.armed (.refl _)) (events q) i safe).symm
      · rfl

#print axioms Cut.terminal_of_out
#print axioms Cut.cleared

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
