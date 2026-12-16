import FormLang.Architecture.ServiceResidentFrontView
import FormLang.Architecture.ServiceResidentFrontRing
import FormLang.Architecture.ServiceResidentFrontByte

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResidentPacked ServiceResident.Raw

/-- Setup RAM before any nonce stores. -/
def State.seed : State → Prime.Mem
  | .prior (.setup p) | .prior (.serial p _) | .prior (.scrub p _ _)
  | .intake p _ | .refusal p _ _ => p.mem

theorem Reached.source_eq {x ie st d v} (h : Reached x ie st d v) (a : Nat) :
    v.source a = if 0x11b408 ≤ a ∧ a < 0x11b408 + v.written then d (a-0x11b408)
      else Prime.image v.seed a := by
  cases h with
  | setup _ | serial _ _ | scrub _ _ =>
    split
    · next bad => simp only [State.written] at bad; omega
    · rfl
  | @intake p s _ t | @refusal p s _ _ t _ _ =>
    simp only [State.source, State.written, State.seed, t.memory]
    exact bytes_input (Prime.arrive x p) d (committed s) a

theorem Tracked.ring {ram cpu plan x p d s} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (a : Tracked (Prime.arrive x p) d s) :
    Scheduler.Table s.base (Sys.Kernel.rec 15) 0 ∧ s.base.m.mem 0x11b018 = 0x1003da ∧
    ServiceResidentPages.Ready resident (Prime.image s.base.m.mem) ∧
    ServiceResidentWipe.Scrub.Text (Prime.image s.base.m.mem) := by
  rw [a.memory]
  apply saved boot set
  rw [window_length]
  unfold committed
  have := a.bound
  split <;> omega

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
