import FormLang.Architecture.ServicePilotExitBridge
import FormLang.Architecture.ServicePilotRecurring

namespace FormLang.Architecture.ServicePilotProbeReset
open Backend.X64
open ServicePilotWitnessElf (pilot)
open ServicePilotReset (suspended)
open ServicePilotRecurring (Cleared)
open ServicePilotRestoreRaw (raw off private_byte)

/-- Reset starts after priming, but the return and memory guarantees refer to
    the accepted state before priming. -/
structure Finished (x out : XSt) : Prop where
  reset : ∃ w, XSteps Scrub.reset 0 (ServicePilotReset.enter (ServicePilotResetHits.prime x))
      28 w 11283 ∧ fetchX Scrub.reset 28 = some .ret ∧
      ServicePilotReturn.finish pilot w = some (x.m.mem (suspended x+48),out)
  post : ServicePilotReturn.Post x out
  caller : ∀ a, suspended x ≤ a → out.m.mem a = x.m.mem a
  retained : ServicePilotResetRetention.Retained pilot x out
  count : out.m.mem 0x117018 = x.m.mem 0x117018
  clean : ∀ old, Cleared (raw out old)

/-- The terminal suffix needs sound, not necessarily cold, paging caches.
    Only the counter argument distinguishes this from a normal return. -/
theorem finish {x : XSt} (s : ServicePilotExitBridge.Supervisor pilot x)
    (sp : x.r RSP = 0x10cf48) (room : 0x117020+64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (pass : ServicePilotTerminal.allowed x) (forward : x.df = false)
    (notNormal : x.m.mem 0x117000 ≠ 129) : ∃ out, Finished x out := by
  obtain ⟨t,r,k⟩ := ServicePilotResetHits.pilot_checks
  obtain ⟨_,w,out,run,ret,done,post,caller⟩ := ServicePilotResetHits.terminal t r k
    s.live s.psc s.cpl sp room limit align pass forward
  have keep := ServicePilotResetRetention.retained_reset ServicePilotRetirement.pilot_checks
    s.live s.psc s.cpl sp room limit align run done
  refine ⟨out,⟨w,run,ret,done⟩,post,caller,keep,keep.counter.trans (ite_eq_right notNormal),?_⟩
  intro old
  refine ⟨fun a lo hi => ?_, fun a lo hi => ?_, (off _ _ (by decide)).trans post.dead⟩
  · exact (private_byte out old a (.inl ⟨lo,hi⟩)).trans (post.arena a lo hi)
  · exact (private_byte out old a (.inr (.inl ⟨lo,hi⟩))).trans (post.frame a lo hi)

#print axioms finish
end FormLang.Architecture.ServicePilotProbeReset
