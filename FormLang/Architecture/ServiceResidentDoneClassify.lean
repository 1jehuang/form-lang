import FormLang.Architecture.ServiceResidentDoneFinal
import FormLang.Architecture.ServiceResidentDoneObserved
import FormLang.Architecture.ServiceResidentDoneAlways
import FormLang.Architecture.ServiceResidentDoneLimits
import FormLang.Architecture.ServiceResidentEnrollLinked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- What is guaranteed *after* a successful READY. A finite missing wake is
not confused with an infinite supply of idle samples or a terminal OUT. -/
def Result (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (st d : Status)
    (f : Mask.Supply) (s : S) :=
  (Mask.Forever st d f s ∧ ∀ ie k, ∃ u, launch x ie st d f k = some u ∧ ¬Terminal u) ∨
  (∃ n t, Mask.Stuck st d f s n t ∧ ∀ ie,
    launch x ie st d f (Enroll.price s.reads h + n) = some (.active t) ∧
    (∀ k, Enroll.price s.reads h + n < k → launch x ie st d f k = none) ∧
    ∀ k u, launch x ie st d f k = some u → ¬Terminal u) ∨
  ∃ n t, Decision ram x h st d f s n t ∧ n ≤ 8*(t.reads-s.reads)+112 ∧
    ∀ ie, Finished x ie st d f (Enroll.price s.reads h + (n + extra t)) (finalState t)

theorem classify {ram x h s st d} (a : Enroll.Started ram x st d h s)
    (live : Entry ram x h s) (f : Mask.Supply) : Result ram x h st d f s := by
  rcases live.total st d f with wait | ⟨n,t,p⟩ | ⟨n,t,p⟩
  · exact .inl ⟨wait,silent a wait⟩
  · refine .inr (.inl ⟨n,t,p,fun ie => ?_⟩)
    obtain ⟨arrive,_,stopped⟩ := stalled a p ie
    exact ⟨arrive,stopped,unavailable a p ie⟩
  · exact .inr (.inr ⟨n,t,p,p.bound.1,p.final a⟩)

/-- The raw observation horizon controls the receipt only. It does not
force a mask to be ready or authorize an invented early return. -/
def Linked (ram : BootByteWalk.Bytes) (x : XSt) (st d : Status) (j : Nat)
    (ops : List Traffic.Op) (tag : ServiceResident.Raw.Tag) :=
  (∃ n t, Enroll.Failure x st d j ops tag n t ∧ ∀ ie f,
    Finished x ie st d f n (.before t)) ∨
  ∃ h s rest, Enroll.Started ram x st d h s ∧ s.reads ≤ j ∧ ops = Enroll.opening h ++ rest ∧
    Traffic.Walk st 0 (Enroll.opening h) s.reads true (Enroll.opening h) ∧
    Entry ram x h s ∧ ∀ f, Result ram x h st d f s

theorem linked {ram cpu plan x st d j ops tag} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Linked ram x st d j ops tag) : Linked ram x st d j ops tag := by
  rcases a with ⟨n,t,fail⟩ | ⟨h,s,rest,ready,le,eq,w⟩
  · refine .inl ⟨n,t,fail,fun ie f => ?_⟩
    obtain ⟨run,out⟩ := early_stop fail ie f
    exact finished run out
  · have live := prepared boot ready
    exact .inr ⟨h,s,rest,ready,le,eq,w,live,classify ready live⟩

#print axioms classify
#print axioms linked

end FormLang.Architecture.ServiceResidentWitnessElf.Done
