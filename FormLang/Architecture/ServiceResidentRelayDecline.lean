import FormLang.Architecture.ServiceResidentRelayLimit
import FormLang.Architecture.ServiceResidentRelayReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, removing both decline cuts preserves
state and replies even when the suffix stops during return or scrubbing. -/
theorem declined {ram c plan x ie st d f q r l w rs} (boot : Startup.Run ram c plan x)
    (path : Submit.decline x ie st d f q r l = some (w, rs)) :
    execute x ie st d f (q ++ r ++ l) = some (w, rs) := by
  cases p : Submit.execute x ie st d f q r with
  | none => simp [Submit.decline, p] at path
  | some z =>
    obtain ⟨y, ys⟩ := z
    obtain ⟨_, _, front, pc⟩ := Submit.launched p
    -- Keep the dispatch witness alongside the refusal during inversion.
    obtain ⟨s, h, _, _, read⟩ := Submit.contract boot front pc
    rcases read.result with ⟨_, _, _, _, _, _, _, skip⟩ | ⟨k, u, v, bad⟩
    · rw [skip] at path; contradiction
    have time := ((bad.enabled r l).mp (by rw [path]; simp)).1
    have pre := initial boot read.input.launch.trace.actual
    have hand : Done.hand ie u = .active u := by simp [Done.hand, bad.reject.pc]
    rw [bad.reject.project boot read.input.fixed bad.read time l] at path
    rw [factor boot, ticks_append, ticks_append, time]
    unfold launch at pre ⊢
    rw [cpu_add, cpu_add, pre, Option.bind_some, intake bad.reject.path.path,
      Option.bind_some, ← hand, post_eq bad.reject.ret bad.reject.back.pc]
    exact path

#print axioms declined

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
