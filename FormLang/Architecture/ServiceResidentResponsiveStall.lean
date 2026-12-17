import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)

theorem finishes {st irq x s} (p : ResponsiveInput st irq) (a : Mask.Start x s)
    (d : Status) : ∃ n t, Mask.Clock st d irq s n t := by
  have refused : Mask.Refused x st d irq s → ∃ n t, Mask.Clock st d irq s n t := by
    rintro ⟨n,t,c,_⟩
    exact ⟨n,t,c⟩
  rcases ServiceResident.Abort.idle st s.reads (d s.rx) with forever | ⟨lo,b,low⟩
  · obtain ⟨n,h⟩ := p.eventual s.reads
    exact False.elim (h (forever n))
  have quiet : Traffic.Quiet st false s.reads (lo-s.reads-1) := by
    cases b
    · obtain ⟨n,rfl,q,_⟩ := Mask.low_bad low
      rwa [show s.reads+n+1-s.reads-1 = n by omega]
    · obtain ⟨n,rfl,q,_⟩ := Mask.low_ok low
      rwa [show s.reads+n+1-s.reads-1 = n by omega]
  have en : Mask.Enough irq s.reads (lo-s.reads-1) := by
    intro j hj
    apply p.wake
    intro k hk
    have : k = 0 := by omega
    subst k
    exact quiet j hj
  cases b
  · exact refused (a.low_error low en)
  have bounded : ∃ hi pass, Traffic.Poll st lo (.rx (d (s.rx+1))) hi pass := by
    simp only [Traffic.Poll, Traffic.Op.waits, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_,_,(Prod.eta _).symm⟩
  obtain ⟨hi,pass,r⟩ := bounded
  cases pass
  · exact refused (a.high_error low en r)
  by_cases h : Mask.pair d s &&& s.r15 = Mask.pair d s
  · obtain ⟨_,_,t,_,_,_,_,_,c,_⟩ := a.passed low en r h
    exact ⟨_,t,c⟩
  · exact refused (a.denied low en r h)

theorem awake {st irq x s d n t} (p : ResponsiveInput st irq) (a : Mask.Start x s)
    (blocked : Mask.Stuck st d irq s n t) : False := by
  obtain ⟨k,u,c⟩ := finishes p a d
  have le := (blocked.cost k).mp ((c.cost k).mpr (Nat.le_refl k))
  obtain ⟨v,path,_,no⟩ := blocked.cuts k le
  have eq := Option.some.inj (path.run.symm.trans c.path.run)
  subst v
  exact no c.done

#print axioms finishes
#print axioms awake

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
