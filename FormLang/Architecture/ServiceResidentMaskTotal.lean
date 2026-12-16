import FormLang.Architecture.ServiceResidentMaskErrors
import FormLang.Architecture.ServiceResidentAbortWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Traffic (Quiet Poll)

variable {s : S} {x : XSt} {st d : Status} {f : Supply} {lo hi : Nat}

theorem Start.passed (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo true)
    (en : Enough f s.reads (lo-s.reads-1)) (r : Poll st lo (.rx (d (s.rx+1))) hi true)
    (ok : pair d s &&& s.r15 = pair d s) : Allowed st d f s := by
  have seen : Seen st d s lo hi := ⟨p,r,ok⟩
  obtain ⟨pos,gt,cap,t,c,h,reads⟩ := a.accept seen en
  exact ⟨lo,hi,t,seen,en,by omega,by omega,cap,c,h,reads⟩

private theorem lowQuiet {b : Bool} (p : Poll st s.reads (.idle (d s.rx)) lo b) :
    Quiet st false s.reads (lo-s.reads-1) := by
  cases b
  · obtain ⟨n,rfl,q,_⟩ := low_bad p
    rwa [show s.reads+n+1-s.reads-1 = n by omega]
  · obtain ⟨n,rfl,q,_⟩ := low_ok p
    rwa [show s.reads+n+1-s.reads-1 = n by omega]

/-- Total over arbitrary status, data and timer tapes. A UART which never
finishes its idle poll is not silently charged as a high-byte timeout. -/
theorem Start.total (a : Start x s) (st d : Status) (f : Supply) : Outcome x st d f s := by
  rcases ServiceResident.Abort.idle st s.reads (d s.rx) with quiet | ⟨lo,b,p⟩
  · by_cases enough : ∀ n, Enough f s.reads n
    · exact .inl (a.forever quiet enough d)
    obtain ⟨n,no⟩ := Classical.not_forall.mp enough
    exact .inr (.inl (a.starved (quiet n) no d))
  right
  by_cases en : Enough f s.reads (lo-s.reads-1)
  · right
    cases b with
    | false => exact .inl (a.low_error p en)
    | true =>
      have bounded : ∃ hi pass, Poll st lo (.rx (d (s.rx+1))) hi pass := by
        simp only [Traffic.Poll, Traffic.Op.waits, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_,_,(Prod.eta _).symm⟩
      obtain ⟨hi,pass,r⟩ := bounded
      cases pass with
      | false => exact .inl (a.high_error p en r)
      | true =>
        by_cases h : pair d s &&& s.r15 = pair d s
        · exact .inr (a.passed p en r h)
        · exact .inl (a.denied p en r h)
  · exact .inl (a.starved (lowQuiet p) en d)

#print axioms Start.passed
#print axioms Start.total

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
