import FormLang.Architecture.ServicePilotProbeStop

namespace FormLang.Architecture.ServicePilotProbeRefusal
open Backend.X64 (XSt)
open ServicePilotProbeBoot (Startup Plan)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotMailExamples (serial)
open ServicePilotWireWindow (Bytes loop)
open ServicePilotWireStop (Refused)
open ServicePilotWireCut (Stopped)
open ServicePilotPollStop (Finished responsive)
open ServicePilotWirePoll (console)
open ServicePilotFailureTail (report failureBytes)

/-- RX may time out after the planned transfers, but TX stays ready on
this same stream, including at the first index after the timeout. -/
private theorem diagnostic (y : XSt) (n j : Nat) :
    (report y (responsive n) j).emitted = failureBytes := by
  have same : console (responsive n) j = console (fun _ => 0x21) j := by
    rw [ServicePilotPollStop.tx]
    funext i
    change true = ((0x21 : UInt8) &&& 0x20 != 0)
    decide +kernel
  rw [report, same]
  exact (ServicePilotFailureTail.always_ready y j).2.2

/-- The given startup admits a stopped execution exactly on parser refusal.
The status stream is existential, not a readiness assumption on the port. -/
theorem refused_iff {ram : BootByteWalk.Bytes} {x b : XSt} {p : Plan}
    (h : Startup ram x p b) (f : Schedule) (plans : Plans) (bs : Bytes) :
    loop 6 serial bs = none ↔ ∃ s c log unread j mid y n d o,
      Refused 6 serial bs c ∧ Stopped 6 serial bs c log unread ∧ Finished s c.reason log j ∧
      ServicePilotProbeStop.Failed ram x p f plans b s c j mid y n d o ∧
      (report y s j).emitted = failureBytes := by
  have cutoff := ServicePilotWireStop.cutoff_iff (w := serial) (n := 6) (Nat.le_refl _)
    (Nat.le_refl _) (by decide) bs
  constructor
  · intro bad
    obtain ⟨c, cut⟩ := Option.isSome_iff_exists.mp (cutoff.mpr bad)
    have ref := (ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).2
    obtain ⟨log, unread, wire⟩ := ServicePilotWireCut.exists_stopped ref (Nat.le_refl _)
      (Nat.le_refl _) (by decide)
    have poll := ServicePilotPollStop.realize c.reason log
    obtain ⟨mid, y, n, d, o, failed⟩ := ServicePilotProbeStop.stopped h f plans ref wire poll
    exact ⟨_, c, log, unread, _, mid, y, n, d, o, ref, wire, poll, failed, diagnostic y _ _⟩
  · rintro ⟨_, c, _, _, _, _, _, _, _, _, ref, _⟩
    exact cutoff.mp (Option.isSome_iff_exists.mpr ⟨c,
      ServicePilotStopConverse.recover ref (Nat.le_refl _) (Nat.le_refl _) (by decide)⟩)

#print axioms refused_iff
end FormLang.Architecture.ServicePilotProbeRefusal
