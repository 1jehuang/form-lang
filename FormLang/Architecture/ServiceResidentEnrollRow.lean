import FormLang.Architecture.ServiceResidentEnrollSegment
import FormLang.Architecture.ServiceResidentEnrollScatter
import FormLang.Architecture.ServiceResidentEnrollSelect
import FormLang.Architecture.ServiceResidentEnrollLink
import FormLang.Architecture.ServiceResidentEnrollStore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (write)

def front (i : Nat) := if i = 16 then 0x11e31b else 0x11e2ce

def records (ps : Store) := Traffic.receive (ps.flatMap fun p => putAccount p.2)

structure Row (x : XSt) (p : Prime.S) (m i : Nat) (c : Core) : Prop extends Active x p c where
  mask : c.si = m
  id : c.r9 = i
  addr : c.r10 = 0x11b808+16*i

variable {x : XSt} {p : Prime.S} {m i : Nat} {c v : Core}

theorem Row.next (a : Row x p m i c) :
    Row x p m (i+1) {c with r9 := i+1, r10 := 0x11b808+16*(i+1)} :=
  ⟨⟨⟨⟨a.rbx,a.r12,a.r13,a.r14,a.r15⟩,a.sp,a.mem,a.text⟩,a.saved⟩,a.mask,rfl,rfl⟩

theorem Row.enabled (a : Row x p m i c) (lt : i < 16) (on : testBit m i = true)
    (st d : Status) (j : Nat) : Path st d 2 c (front i) j c 0x11e2d4 j := by
  have path := select a.text st d j
  rw [a.mask,a.id,ite_eq_left on] at path
  rw [front,ite_eq_right (by omega)]
  exact path

theorem Row.disabled (a : Row x p m i c) (lt : i < 16) (off : testBit m i = false) :
    Segment x p c (front i) [] 6 (front (i+1))
      (fun u => Row x p m (i+1) u ∧ u.base = c.base) := by
  refine Segment.hop (c := c) (v := {c with r9 := i+1, r10 := 0x11b808+16*(i+1)}) ?_ rfl rfl ?_
  case refine_2 => exact ⟨a.next,rfl⟩
  intro st d j
  have path := select a.text st d j
  rw [a.mask,a.id,ite_eq_right (by simp [off])] at path
  rw [front,ite_eq_right (by omega)]
  exact path.then (advance a.text st d j i a.id a.addr lt)

theorem records_cons (i : Nat) (b : Sys.KService.Account) (ps : Store) :
    records ((i,b)::ps) = Traffic.receive (putAccount b) ++ records ps := by
  simp [records,Traffic.receive]

#print axioms Row.enabled
#print axioms Row.disabled
#print axioms records_cons

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
