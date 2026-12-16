import FormLang.Architecture.ServiceResidentMaskTotal
import FormLang.Architecture.ServiceResidentMaskApart
import FormLang.Architecture.ServiceResidentMaskResume
import FormLang.Architecture.ServiceResidentMaskImmediate
import FormLang.Architecture.ServiceResidentMaskTime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResident.Grant

/-- From any installed header reached by a mixed pulse schedule. No
permission to reboot or reparse a presumed good input is part of Entry. -/
structure Entry (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (s : S) : Prop where
  installed : Enroll.Installed ram x h s
  start : Start x s

variable {ram x h s} {st d : Status} {f : Supply}

theorem entry {cpu plan ie q rs} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs))
    (a : Enroll.Installed ram x h s) : Entry ram x h s := ⟨a,initial boot r a⟩

/-- The status tape and timer supply can both stall. All finite cuts of
any actual run preserve the frame, also while parked or waiting forever. -/
theorem Entry.path (a : Entry ram x h s) {n v} (p : follow st d f n s = some v) :
    Path st d f n s v := by
  have fromClock {k u} (c : Clock st d f s k u) : Path st d f n s v := by
    have bound := (c.cost n).mp (by rw [p]; simp)
    obtain ⟨t,r,b,_⟩ := c.cuts n bound
    exact Option.some.inj (r.symm.trans p) ▸ b
  rcases a.start.total st d f with inf | ⟨k,t,halted⟩ | ⟨k,t,c,_⟩ | ⟨_,_,_,_,_,_,_,_,c,_⟩
  · obtain ⟨t,q,_⟩ := inf.every n
    exact Option.some.inj (q.run.symm.trans p) ▸ q
  · have bound := (halted.cost n).mp (by rw [p]; simp)
    obtain ⟨u,q,_⟩ := halted.cuts n bound
    exact Option.some.inj (q.run.symm.trans p) ▸ q
  · exact fromClock c
  · exact fromClock c

/-- Invert a returned or selected *observed* run, including status and
readback evidence. Only the code after the respective PC remains projected. -/
theorem Entry.endAt (a : Entry ram x h s) {n v} (p : follow st d f n s = some v)
    (endPC : exit v.pc) :
    Clock st d f s n v ∧ ((Returned x v ∧ Cause st d s v ∧ n ≤ 8*(v.reads-s.reads)+36 ∧
      ServiceResidentBus.Certified (machine v) 0x1003da false 20523) ∨
    (Selected d s v ∧ Enroll.Prepared ram x h v ∧ ∃ lo,
      Seen st d s lo v.reads ∧ Enough f s.reads (lo-s.reads-1) ∧
      s.reads < lo ∧ lo < v.reads ∧ v.reads-lo ≤ 1000000 ∧
      n = acceptedCost (lo-s.reads) (v.reads-lo) ∧ 36 ≤ n ∧ n ≤ 8*(v.reads-s.reads)+27)) := by
  have c := (a.path p).clock endPC
  refine ⟨c,?_⟩
  rcases a.start.total st d f with inf | ⟨k,t,halted⟩ | ⟨k,t,b,r,y,z⟩ |
      ⟨lo,hi,t,w,en,lt,gt,cap,b,r,reads⟩
  · obtain ⟨u,q,_⟩ := inf.every (n+1)
    have := (c.cost _).mp (show follow st d f (n+1) s ≠ none by rw [q.run]; simp)
    omega
  · obtain ⟨u,q,_,notDone⟩ := halted.cuts n ((halted.cost n).mp (by rw [p]; simp))
    obtain rfl := Option.some.inj (q.run.symm.trans p)
    contradiction
  · obtain ⟨rfl,rfl⟩ := unique c b
    exact .inl ⟨r,y,z,shutdown a.installed c.path.keep r.zero⟩
  · obtain ⟨rfl,rfl⟩ := unique c b
    subst hi
    obtain ⟨lower,_,upper,_⟩ := charge (lo := lo-s.reads) (by omega) (by omega) cap
    exact .inr ⟨r,r.prepared a.installed c.path,lo,w,en,lt,gt,cap,rfl,lower,by omega⟩

#print axioms entry
#print axioms Entry.path
#print axioms Entry.endAt

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
