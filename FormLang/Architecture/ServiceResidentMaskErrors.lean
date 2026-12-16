import FormLang.Architecture.ServiceResidentMaskFates
import FormLang.Architecture.ServiceResidentMaskCertified

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Traffic (Poll Quiet)

variable {x : XSt} {s : S} {st d : Status} {f : Supply} {lo hi : Nat}

private theorem lowCost_cap (n : Nat) : lowCost n ≤ 8*n+4 := by
  unfold lowCost; split <;> omega

private theorem pollCost_cap (n : Nat) (pos : 0 < n) : pollCost n ≤ 8*n+1 := by
  unfold pollCost; split <;> omega

/-- All terminal branches execute the actual return, including the
simultaneous-error case before a byte is read. -/
theorem Start.low_error (a : Start x s) (bad : Poll st s.reads (.idle (d s.rx)) lo false)
    (en : Enough f s.reads (lo-s.reads-1)) : Refused x st d f s := by
  obtain ⟨pos,t,p,e,reads,rx⟩ := a.failed bad en
  exact ⟨_,t,p.clock e.done,e,.low (reads.symm ▸ bad) rx,by
    have := lowCost_cap (lo-s.reads-1); omega⟩

theorem Start.high_error (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo true)
    (en : Enough f s.reads (lo-s.reads-1)) (bad : Poll st lo (.rx (d (s.rx+1))) hi false) :
    Refused x st d f s := by
  obtain ⟨pos,v,pre,h,r⟩ := a.first p en
  have b : Poll st v.reads (.rx (d v.rx)) hi false := by rwa [r,h.rx]
  obtain ⟨gt,cap,k,t,cost,z,e,num,rx⟩ := h.bad (f := f) b
  exact ⟨_,t,(pre.join z).clock e.done,e,.high p (num.symm ▸ bad) rx,by
    have := lowCost_cap (lo-s.reads-1); omega⟩

theorem Start.denied (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo true)
    (en : Enough f s.reads (lo-s.reads-1)) (r : Poll st lo (.rx (d (s.rx+1))) hi true)
    (bad : pair d s &&& s.r15 ≠ pair d s) : Refused x st d f s := by
  obtain ⟨pos,gt,cap,v,path,h,reads⟩ := a.both p en r
  obtain ⟨t,z,e,num,rx⟩ := h.denied (st := st) (f := f) bad
  have eq := num.trans reads
  exact ⟨_,t,(path.join z).clock e.done,e,.denied p (eq.symm ▸ r) bad rx,by
    have := lowCost_cap (lo-s.reads-1)
    have := pollCost_cap (hi-lo) gt
    omega⟩

#print axioms Start.low_error
#print axioms Start.high_error
#print axioms Start.denied

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
