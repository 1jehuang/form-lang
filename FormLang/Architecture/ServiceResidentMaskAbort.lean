import FormLang.Architecture.ServiceResidentMaskStages
import FormLang.Architecture.ServiceResidentMaskWait
import FormLang.Architecture.ServiceResidentMaskKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

variable {st d : Status} {f : Supply} {x : XSt} {s t : S} {i j n : Nat}

theorem Waiting.store (a : Waiting x s t) (pc : t.pc = lowPC n) (r : Ready st false t.reads) :
    ∃ v, Path st d f 14 t v ∧ Half x d s v ∧ v.reads = t.reads+1 := by
  have h := a.held
  have poll : At st d 6 t.toCore (lowPC n) t.reads 1 t.toCore 0x11e48f (t.reads+1) 1 := by
    unfold lowPC
    by_cases e : n = 0
    · rw [ite_eq_left e]; exact seek h.text h.bx r
    · rw [ite_eq_right e]; exact awake h.text h.bx r
  have run := poll.join (byte h.text h.sp (.inl h.bp) h.tx)
  rw [ite_eq_left h.bp, ← pc] at run
  rw (occs := .pos [1]) [← a.one] at run
  obtain ⟨_,_,_,_,trail⟩ := run t.ax t.dx t.zf t.cf
  refine ⟨_, .cpu trail, ⟨rfl,rfl,h.sp,h.bx,h.tx,?_,h.text.got (.inl h.bp),?_,
    congrArg Nat.succ a.rx,a.mask,⟨t.base,?_⟩⟩,rfl⟩
  · exact congrArg Nat.succ h.bp
  · exact h.saved.transport fun p lo _ => trail.keep p (by unfold Away; omega)
  · change ServiceResidentPacked.store t.base t.toCore.bp (d t.rx) = _
    rw [h.bp, a.rx]

theorem Waiting.bad (a : Waiting x s t) (pc : t.pc = lowPC n) (r : st t.reads &&& 0x1e ≠ 0) :
    ∃ v, Path st d f 15 t v ∧ Returned x v ∧ v.reads = t.reads+1 ∧ v.rx = s.rx := by
  have h := a.held
  have poll : At st d 4 t.toCore (lowPC n) t.reads 1 t.toCore 0x11e48b (t.reads+1) 1 := by
    unfold lowPC
    by_cases e : n = 0
    · rw [ite_eq_left e]; exact fault h.text h.bx r
    · rw [ite_eq_right e]; exact broken h.text h.bx r
  obtain ⟨u,p,core,q,reads,cx⟩ := (poll.join (clear h.text)).applyTo pc a.one f
  have held : Held x u.toCore := core.symm ▸ h
  obtain ⟨v,b,ret,j,k⟩ := returned (st := st) (d := d) (f := f) q cx held.text held.sp held.saved
  exact ⟨v,.join p b,ret,j.trans reads,k.trans ((congrArg Core.rx core).trans a.rx)⟩

#print axioms Waiting.store
#print axioms Waiting.bad

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
