import FormLang.Architecture.ServiceResidentMaskOutcome
import FormLang.Architecture.ServiceResidentMaskReturn
import FormLang.Architecture.ServiceResidentMaskByte
import FormLang.Architecture.ServiceResidentMaskEntry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Between the two data reads. The second store must reuse the
exact qword containing the first, with no intervening low-byte retry. -/
structure Half (x : XSt) (d : Status) (s t : S) : Prop where
  pc : t.pc = 0x11e428
  zero : t.cx = 0
  sp : t.sp = 0x11af90
  bx : t.bx = 0x3fd
  data : t.r12 = 0x3f8
  bp : t.bp = 0x11afcf
  text : Text t.base.m.mem
  saved : Prologue.Saved x t.base
  rx : t.rx = s.rx+1
  mask : t.r15 = s.r15
  low : ∃ y, t.base = ServiceResidentPacked.store y 0x11afce (d s.rx)

structure Full (x : XSt) (d : Status) (s t : S) : Prop where
  pc : t.pc = 0x11e4a6
  zero : t.cx = 0
  sp : t.sp = 0x11af90
  text : Text t.base.m.mem
  saved : Prologue.Saved x t.base
  rx : t.rx = s.rx+2
  mask : t.r15 = s.r15
  read : Enroll.maskAt t.base.m.mem 0x11afce = pair d s

/-- Share the epilogue between all three refusal causes. -/
theorem returned {st d : Status} {f : Supply} {x : XSt} {s : S}
    (pc : s.pc = 0x11e450) (cx : s.cx = 0) (t : Text s.base.m.mem)
    (sp : s.sp = 0x11af90) (saved : Prologue.Saved x s.base) :
    ∃ v, Path st d f 9 s v ∧ Returned x v ∧ v.reads = s.reads ∧ v.rx = s.rx := by
  obtain ⟨c,p,a,b,e,g,h,i⟩ := s
  change p = _ at pc
  change b = _ at cx
  subst p b
  obtain ⟨v,r,q,u,z,_,j,k,_,callee⟩ := ret (c := c) (i := i) (ax := a) (dx := e) (z := g)
    (f := h) (st := st) (d := d) t sp saved
  exact ⟨v,.cpu r,⟨q,u,z,callee⟩,j,k⟩

#print axioms returned

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
