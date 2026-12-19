import FormLang.Machine.PhysicalFetch
import FormLang.Machine.OnlyFault

namespace FormLang.Machine.FaultSite
open Proc

private theorem plain {f : File} {p q : Nat} {i : Ins} {t u : CPU}
    (v : PhysicalFetch.intact f t.f.mem) (a : one (text f) p (.plain i) = some q)
    (e : i.exec t = some u) : PhysicalFetch.step f p t = some (q,u) := by
  simp [PhysicalFetch.step, PhysicalFetch.view_eq v, tick, one_eq.mp a, e]

theorem fault {f : File} {d : Site} {t : CPU}
    (h : verify (text f) d.pc d.stmt = some d.fall)
    (pre : PhysicalFetch.Before f (fun _ u => PhysicalFetch.intact f u.f.mem) d.cost d.pc t)
    (stop : PhysicalFetch.run f d.cost d.pc t = none) :
    ∃ pc u q, 3 < d.cost ∧ PhysicalFetch.run f 3 d.pc t = some (pc,u) ∧
      d.pc ≤ pc ∧ pc < d.fall ∧ u.f = t.f ∧ u.r .cx = 0 ∧
      (PhysicalFetch.view f u.f.mem).fetch pc = some (.plain .div,q) ∧
      PhysicalFetch.step f pc u = none := by
  rw [PhysicalFetch.run_eq pre] at stop
  have bad := (OnlyFault.accepted_iff t h).mp stop
  have shape : ∃ (x y : Val) (rest : List Ins), y.get t.f = 0 ∧ 3 < d.cost ∧
      lower d.stmt = ⟨operand .ax x :: operand .cx y :: .clearDX :: .div :: rest, none⟩ := by
    unfold Site.cost
    cases eq : d.stmt with
    | binary i op x y =>
      rw [eq] at bad
      cases op <;> try contradiction
      · exact ⟨x,y,[.put .ax (disp i)],bad,by change 3 < 5; decide,rfl⟩
      · exact ⟨x,y,[.fromDX,.put .ax (disp i)],bad,by change 3 < 6; decide,rfl⟩
    | _ => rw [eq] at bad; contradiction
  obtain ⟨x,y,rest,z,lt,body⟩ := shape
  have init : PhysicalFetch.intact f t.f.mem := by
    cases e : d.cost with
    | zero => omega
    | succ n => rw [e, PhysicalFetch.Before] at pre; exact pre.1
  rw [verify,body] at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pc,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hd,h⟩ := Option.bind_eq_some_iff.mp h
  let s := t.set .ax (x.get t.f)
  let r := s.set .cx (y.get s.f)
  let u := r.set .dx 0
  have A := plain init ha (operand_exec .ax x t)
  have B := plain (t := s) init hb (operand_exec .cx y s)
  have C := plain (t := r) (u := u) init hc rfl
  have zero : u.r .cx = 0 := z
  have fetch : (PhysicalFetch.view f u.f.mem).fetch pc = some (.plain .div,q) := by
    rw [PhysicalFetch.view_eq (show PhysicalFetch.intact f u.f.mem from init)]
    exact one_eq.mp hd
  refine ⟨pc,u,q,lt,?_,?_,?_,rfl,zero,fetch,?_⟩
  · rw [PhysicalFetch.run, A, Option.bind_some]
    change PhysicalFetch.run f 2 a s = _
    rw [PhysicalFetch.run, B, Option.bind_some]
    change PhysicalFetch.run f 1 b r = _
    rw [PhysicalFetch.run, C]; rfl
  · have l₁ := (Code.bounded (one_eq.mp ha)).2.1
    have l₂ := (Code.bounded (one_eq.mp hb)).2.1
    have l₃ := (Code.bounded (one_eq.mp hc)).2.1
    omega
  · exact Nat.lt_of_lt_of_le (Code.bounded (one_eq.mp hd)).2.1
      (Nat.le_trans (Nat.le_add_right _ _) (check_bounds h).1)
  · simp [PhysicalFetch.step,tick,fetch,Ins.exec,zero]

end FormLang.Machine.FaultSite
