import FormLang.Architecture.ServiceResidentEchoSelected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Outstanding owner at the scheduler hit, before completion clears its bit. -/
def Enabled (x : XSt) (e : Entry) :=
  x.r 13 < 2^16 ∧ (x.r 13).testBit e.frame.owner = true

theorem sweep {ram f nonce last x cs es z xs ops a k}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k) (small : x.r 13 < 2^16) :
    Packet.Each Enabled es xs := by
  induction s with
  | idle => exact .nil
  | hit _ pick owner _ _ paid _ ih =>
    obtain ⟨eq, bit⟩ := picked pick
    rw [owner] at bit
    rw [← eq] at small
    refine .cons ⟨small, bit⟩ (ih ?_)
    rw [completed paid]
    exact Scheduler.unmark_bound small _

private theorem later {ram f h origin state x bs rs es z xs ops a k}
    (s : Issue.Trace ram f h origin state x bs rs es z xs ops a k) :
    Packet.Each Enabled es xs := by
  induction s with
  | stop => exact .nil
  | turn t _ ih => exact (sweep t.path.steps t.valid.maskFits).append ih

theorem ordered {ram f h origin x b bs es u z rs xs a k}
    (s : Issue.Completion ram f h origin x b bs es u z rs xs a k) (small : x.r 13 < 2^16) :
    Packet.Each Enabled es xs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, first, tail⟩ := s.path
  exact (sweep first.steps small).append (later tail.steps)

#print axioms sweep
#print axioms ordered
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
