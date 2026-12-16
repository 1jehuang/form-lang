import FormLang.Architecture.ServiceResidentMaskStages
import FormLang.Architecture.ServiceResidentMaskGuard

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {x : XSt} {s t : S} {i j n : Nat}

theorem Full.allowed_ports (a : Full x d s t) (ok : pair d s &&& s.r15 = pair d s) :
    ∃ u, Path st d f 8 t u ∧ Selected d s u ∧ u.reads = t.reads ∧ u.bx = t.bx ∧ u.r12 = t.r12 := by
  have g := guard (st := st) (d := d) (c := t.toCore) (i := t.reads)
    (a := d s.rx) (b := d (s.rx+1)) a.text a.sp a.read
  have pass : pair d s &&& t.r15 = pair d s := by rw [a.mask, ok]
  dsimp only at g
  unfold pair at pass
  rw [ite_eq_left pass] at g
  obtain ⟨u,p,h,pc,r,z⟩ := g.applyTo a.pc a.zero f
  refine ⟨u,p,⟨pc,ok,?_,?_,?_,?_,z,?_,?_⟩,r,?_,?_⟩
  · rw [h]; exact a.sp
  · rw [h]; rfl
  · change u.base.r 13 = _
    rw [h]
    exact Nat.mod_eq_of_lt (show pair d s < 2^32 from Nat.lt_trans (small _ _) (by decide))
  · rw [h]; exact a.mask
  · rw [h]; exact a.read
  · rw [h]; exact a.rx
  · rw [h]; rfl
  · rw [h]; rfl

theorem Full.allowed (a : Full x d s t) (ok : pair d s &&& s.r15 = pair d s) :
    ∃ u, Path st d f 8 t u ∧ Selected d s u ∧ u.reads = t.reads := by
  obtain ⟨u,p,h,r,_⟩ := a.allowed_ports (st := st) (f := f) ok
  exact ⟨u,p,h,r⟩

theorem Full.denied (a : Full x d s t) (bad : pair d s &&& s.r15 ≠ pair d s) :
    ∃ u, Path st d f 17 t u ∧ Returned x u ∧ u.reads = t.reads ∧ u.rx = s.rx+2 := by
  have g := guard (st := st) (d := d) (c := t.toCore) (i := t.reads)
    (a := d s.rx) (b := d (s.rx+1)) a.text a.sp a.read
  have fail : pair d s &&& t.r15 ≠ pair d s := by rw [a.mask]; exact bad
  dsimp only at g
  unfold pair at fail
  rw [ite_eq_right fail] at g
  obtain ⟨v,p,h,pc,r,z⟩ := (g.join (clear a.text)).applyTo a.pc a.zero f
  obtain ⟨u,q,b,k,l⟩ := returned (st := st) (d := d) (f := f) (x := x) pc z
    (by rw [h]; exact a.text) (by rw [h]; exact a.sp)
    (a.saved.transport (by rw [h]; intros; rfl))
  exact ⟨u,p.join q,b,k.trans r,l.trans (by rw [h]; exact a.rx)⟩

#print axioms Full.allowed_ports
#print axioms Full.allowed
#print axioms Full.denied

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
