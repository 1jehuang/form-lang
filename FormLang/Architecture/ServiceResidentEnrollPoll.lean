import FormLang.Architecture.ServiceResidentEnrollSense
import FormLang.Architecture.ServiceResidentEnrollCounter
import FormLang.Architecture.ServiceResidentEnrollTest
import FormLang.Architecture.ServiceResidentEnrollRestore
import FormLang.Architecture.ServiceResidentNoncePoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core} {st : Status} {i j n : Nat}

/-- Enter any one of the five finite loops and execute its quiet prefix.
The first two instructions are charged once, not once per sample. -/
theorem skip_trail (t : Text c.base.m.mem) (q : Field) (d : Status) (ax cx dx : Nat)
    (z f : Bool) (silent : Traffic.Quiet st q.tx i n) (lt : n < 1000000) :
    ∃ a e g, Trail st d (2+8*n) (point c q.beginAt i ax cx dx z f)
      (point c q.sense (i+n) a (1000000-n) e g f) := by
  induction n with
  | zero => exact ⟨_,_,_,setup_trail t q st d i ax cx dx z f⟩
  | succ n ih =>
    obtain ⟨a,e,g,path⟩ := ih (fun k h => silent k (by omega)) (by omega)
    obtain ⟨clean,miss⟩ := silent n (by omega)
    have s := sense_trail t q d a (1000000-n) e g f clean
    have b := test_trail t q st d (i+n+1) a (1000000-n) f (st (i+n))
    rw [ite_eq_left miss] at b
    have v := dec_trail t q st d (i+n+1) (Hello.sampled a (st (i+n))) (1000000-n) f (by omega) (by omega)
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.sub_succ, ← Nat.add_assoc]
    exact ⟨_,_,_,Trail.join path (Trail.join (Trail.join s b) v)⟩

theorem skip (t : Text c.base.m.mem) (q : Field) (d : Status) (ax cx dx : Nat)
    (z f : Bool) (silent : Traffic.Quiet st q.tx i n) (lt : n < 1000000) :
    ∃ a e g, run st d (2+8*n) (point c q.beginAt i ax cx dx z f) =
      some (point c q.sense (i+n) a (1000000-n) e g f) := by
  obtain ⟨a,e,g,h⟩ := skip_trail t q d ax cx dx z f silent lt
  exact ⟨a,e,g,h.run⟩

theorem poll (t : Text c.base.m.mem) (q : Field) (d : Status) {op : Traffic.Op}
    (fixed : op.waits = false) (dir : op.transmit = q.tx) (p : Traffic.Poll st i op j true) :
    Path st d (8*(j-i)) c q.beginAt i c q.transfer j := by
  have hs := Nonce.fixedSuccess fixed p
  rw [dir] at hs
  obtain ⟨n,lt,rfl,silent,ok⟩ := hs
  intro ax cx dx z f
  obtain ⟨a,e,g,path⟩ := skip_trail t q d ax cx dx z f silent lt
  have s := sense_trail t q d a (1000000-n) e g f ok.1
  have b := test_trail t q st d (i+n+1) a (1000000-n) f (st (i+n))
  rw [ite_eq_right ok.2] at b
  rw [show 8*(i+n+1-i) = 2+8*n+4+2 by omega]
  exact ⟨_,_,_,_,_,Trail.join (Trail.join path s) b⟩

theorem refused (t : Text c.base.m.mem) (q : Field) (d : Status) {op : Traffic.Op}
    (fixed : op.waits = false) (dir : op.transmit = q.tx) (p : Traffic.Poll st i op j false)
    (sp : c.sp = 0x11af90) :
    Path st d (q.refused st i j) c q.beginAt i (q.unwind c) 0x11e293 j := by
  have hs := Nonce.fixedFailure fixed p
  rw [dir] at hs
  rcases hs with ⟨rfl,silent,clean⟩ | ⟨n,lt,rfl,silent,line⟩
  · have last := silent 999999 (by decide)
    have eq : q.refused st i (i+1000000) = (2+8*999999+4+2+2) + (if q = .mask then 0 else 2) := by
      simp only [Field.refused, Field.overhead, clean, bne_self_eq_false, Bool.false_eq_true, ite_false]
      omega
    rw [eq]
    refine Path.then (q := q.timeoutPC) (l := i+1000000) ?_ (restore t q st d _ false sp)
    intro ax cx dx z f
    obtain ⟨a,e,g,path⟩ := skip_trail (i := i) (n := 999999) (st := st) t q d ax cx dx z f
      (fun k h => silent k (by omega)) (by decide)
    have s := sense_trail t q d a 1 e g f last.1
    have b := test_trail t q st d (i+1000000) a 1 f (st (i+999999))
    rw [ite_eq_left last.2] at b
    exact ⟨_,_,_,_,_,Trail.join (Trail.join (Trail.join path s) b) (timeout_trail t q st d _ _ f)⟩
  · have eq : q.refused st i (i+n+1) = (2+8*n+(4 + if q.tx then 1 else 0)) +
        (if q = .mask then 0 else 2) := by
      rw [Field.refused, Field.overhead, ite_eq_left (bne_iff_ne.mpr line)]
      omega
    rw [eq]
    refine Path.then (q := q.errorPC) ?_ (restore t q st d _ true sp)
    intro ax cx dx z f
    obtain ⟨a,e,g,path⟩ := skip_trail t q d ax cx dx z f silent lt
    rw [Nat.add_sub_cancel] at line
    exact ⟨_,_,_,_,_,Trail.join path (bad_trail t q d a _ e g f line)⟩

#print axioms refused
#print axioms skip_trail
#print axioms skip
#print axioms poll

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll