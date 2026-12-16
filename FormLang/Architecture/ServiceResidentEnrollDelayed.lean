import FormLang.Architecture.ServiceResidentEnrollChecked
import FormLang.Architecture.ServiceResidentEnrollBoundary
import FormLang.Architecture.ServiceResidentEnrollLatency
import FormLang.Architecture.ServiceResidentEnrollStopped

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident ServiceResident.Raw

/-- For arbitrary successful UART samples, the credit readback, the
linked startup, remaining operations and final return agree on their
bytes, clock and machine. Delays do not force a replay at first-ready. -/
theorem completed {ram x f st tail limit j ops h m xs u n bs t}
    (verified : Grant.Verified h m xs u n bs t)
    (r : Receipt ram x f st (Grant.offered t.input tail) limit j ops .stopped)
    (obs : Grant.Observed ram x f st j ops .stopped h bs t m n)
    (live : Linked ram x st (Grant.offered t.input tail) j ops .stopped) :
    ops = Traffic.schedule h bs ∧ ∃ v rs y k,
      Started ram x st (Grant.offered t.input tail) h v ∧ v.reads ≤ j ∧
      Traffic.Walk st v.reads (Traffic.rounds h h.start bs) j true (Traffic.rounds h h.start bs) ∧
      Complete ram x f h bs t u n st j v rs y k := by
  obtain ⟨all,w⟩ := whole verified.run r obs
  rcases live with ⟨_,_,bad⟩ | ⟨g,v,_,a,le,_,pre⟩
  · cases bad.refused
  obtain ⟨valid,eq⟩ := Nonce.offer verified tail
  obtain rfl := same_header valid a.valid eq a.tape
  obtain ⟨rs,y,k,c⟩ := complete a.installed verified f w
  exact ⟨all,v,rs,y,k,a,le,opening_walk a w pre,c⟩

/-- The header is also pinned on every other post-enrollment path,
including a stalled low-mask poll and a rejection in a later turn. -/
theorem offered {ram x st tail j ops tag h m xs u n bs t}
    (verified : Grant.Verified h m xs u n bs t)
    (live : Linked ram x st (Grant.offered t.input tail) j ops tag) :
    (∃ k z, Failure x st (Grant.offered t.input tail) j ops tag k z) ∨
      ∃ v rest, Started ram x st (Grant.offered t.input tail) h v ∧ v.reads ≤ j ∧
        ops = Traffic.startup h ++ rest ∧
        Traffic.Walk st 0 (Traffic.startup h) v.reads true (Traffic.startup h) := by
  rcases live with t | ⟨g,v,rest,a,le,eq,w⟩
  · exact .inl t
  obtain ⟨valid,input⟩ := Nonce.offer verified tail
  obtain rfl := same_header valid a.valid input a.tape
  rw [startup valid] at eq w
  exact .inr ⟨v,rest,a,le,eq,w⟩

#print axioms completed
#print axioms offered

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
