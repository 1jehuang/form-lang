import FormLang.Architecture.ServiceResidentMaskPlan
import FormLang.Architecture.ServiceResidentMaskAbort
import FormLang.Architecture.ServiceResidentMaskSecond
import FormLang.Architecture.ServiceResidentMaskResult
import FormLang.Architecture.ServiceResidentMaskTimeout

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Traffic (Poll Quiet)

variable {x : XSt} {s : S} {st d : Status} {f : Supply} {lo hi : Nat}

/-- The first byte was stored at the actual input cursor. A timer is
required only for the misses preceding the final low sample. -/
theorem Start.first (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo true)
    (en : Enough f s.reads (lo-s.reads-1)) :
    0 < lo-s.reads ∧ ∃ t, Path st d f (lowCost (lo-s.reads-1)+14) s t ∧
      Half x d s t ∧ t.reads = lo := by
  obtain ⟨n,rfl,q,r⟩ := low_ok p
  rw [show s.reads+n+1-s.reads-1 = n by omega] at en ⊢
  obtain ⟨v,path,w,pc,reads⟩ := a.wait q en d
  rw [← reads] at r
  obtain ⟨t,h,half,num⟩ := w.store (d := d) (f := f) pc r
  exact ⟨by omega,t,path.join h,half,by omega⟩

theorem Start.failed (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo false)
    (en : Enough f s.reads (lo-s.reads-1)) :
    0 < lo-s.reads ∧ ∃ t, Path st d f (lowCost (lo-s.reads-1)+15) s t ∧
      Returned x t ∧ t.reads = lo ∧ t.rx = s.rx := by
  obtain ⟨n,rfl,q,r⟩ := low_bad p
  rw [show s.reads+n+1-s.reads-1 = n by omega] at en ⊢
  obtain ⟨v,path,w,pc,reads⟩ := a.wait q en d
  rw [← reads] at r
  obtain ⟨t,h,bad,num,rx⟩ := w.bad (d := d) (f := f) pc r
  exact ⟨by omega,t,path.join h,bad,by omega,rx⟩

theorem Start.both (a : Start x s) (p : Poll st s.reads (.idle (d s.rx)) lo true)
    (en : Enough f s.reads (lo-s.reads-1)) (r : Poll st lo (.rx (d (s.rx+1))) hi true) :
    0 < lo-s.reads ∧ 0 < hi-lo ∧ hi-lo ≤ 1000000 ∧
    ∃ t, Path st d f (lowCost (lo-s.reads-1)+14+(pollCost (hi-lo)+8)) s t ∧
      Full x d s t ∧ t.reads = hi := by
  obtain ⟨pos,v,path,w,reads⟩ := a.first p en
  rw [← reads, ← w.rx] at r
  obtain ⟨gt,le,t,h,full,num⟩ := w.full (f := f) r
  rw [reads] at gt le h
  exact ⟨pos,gt,le,t,path.join h,full,num⟩

theorem Selected.done {v : S} (a : Selected d s v) : exit v.pc := by
  rw [a.pc,acceptPC]
  split <;> simp [exit]

theorem Returned.done {v : S} (a : Returned x v) : exit v.pc := .inl a.pc

/-- The successful clock includes the repeated low CALLs and every
bounded wait, with no assumption that either first sample succeeds. -/
theorem Start.accept (a : Start x s) (p : Seen st d s lo hi)
    (en : Enough f s.reads (lo-s.reads-1)) :
    0 < lo-s.reads ∧ 0 < hi-lo ∧ hi-lo ≤ 1000000 ∧
    ∃ v, Clock st d f s (acceptedCost (lo-s.reads) (hi-lo)) v ∧ Selected d s v ∧
      v.reads = hi := by
  obtain ⟨pos,gt,le,t,path,b,reads⟩ := a.both p.low en p.high
  obtain ⟨v,r,h,num⟩ := b.allowed (st := st) (f := f) p.ok
  have all := path.join r
  rw [show lowCost (lo-s.reads-1)+14+(pollCost (hi-lo)+8)+8 =
    acceptedCost (lo-s.reads) (hi-lo) by unfold acceptedCost; omega] at all
  exact ⟨pos,gt,le,v,all.clock h.done,h,num.trans reads⟩

#print axioms Start.first
#print axioms Start.failed
#print axioms Start.both
#print axioms Start.accept

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
