import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.RegBody
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

variable {c : Call} {h : Homes} {s : State} {t : HW}

private theorem bound {j : Nat} (u : Obj.used h j) : h j ≤ 12 := by
  simp [Obj.used] at u
  exact u.1.2

private theorem temp (r : RegRel c h s t) {j : Nat} (lo : 12 < j) (hi : j < 15)
    (v : Word) (cf zf : Bool) : RegRel c h s {t.set j v with cf, zf} := by
  refine ⟨?_, ?_, ?_, r.saves, r.data, r.ret⟩
  · simp only [HW.set, put, ite_eq_right (show 4 ≠ j by omega), r.sp]
  · simp only [HW.set, put, ite_eq_right (show 15 ≠ j by omega), r.base]
  · intro i u
    have := bound u
    simp only [HW.set, put, ite_eq_right (show h i ≠ j by omega), r.homes i u]

private theorem assign (ok : Valid h) (r : RegRel c h s t) {d : Nat} (u : Obj.used h d)
    (v : Word) : RegRel c h (s.set d v) (t.set (h d) v) := by
  have hd := bound u
  have ne : 4 ≠ h d := by simp [Obj.used] at u; exact Ne.symm u.2
  refine ⟨?_, ?_, ?_, r.saves, r.data, r.ret⟩
  · simp only [HW.set, put, ite_eq_right ne, r.sp]
  · simp only [HW.set, put, ite_eq_right (show 15 ≠ h d by omega), r.base]
  · intro i ui
    have eq : h i = h d ↔ i = d := ⟨ok.inj i d ui u, congrArg h⟩
    simp only [HW.set, State.set, put, eq, r.homes i ui]

private theorem store (r : RegRel c h s t) {p : Word} {n : Nat} (a : Apart c 6 p n)
    (v : Word) : RegRel c h {s with mem := writeLE s.mem p v n}
      {t with mem := writeLE t.mem p v n} :=
  ⟨r.sp, r.base, r.homes, fun i hi => (a.slot t.mem v hi).trans (r.saves i hi),
    r.data.write p v n, (a.ret t.mem v).trans r.ret⟩

private theorem subtract (r : RegRel c h s t) {x y : Nat} (ux : Obj.used h x) (uy : Obj.used h y) :
    let q := linear t [.mov 14 (h x),.zero 13,.sub 14 (h y),.cmovB 14 13]
    RegRel c h s q ∧ q.r 14 = (if s.r x < s.r y then 0 else s.r x - s.r y) := by
  let b := exec (exec t (.mov 14 (h x))) (.zero 13)
  have rb : RegRel c h s b := temp (temp r (j := 14) (by decide) (by decide) (t.r (h x)) t.cf t.zf)
    (j := 13) (by decide) (by decide) 0 false true
  have bx : b.r 14 = s.r x := r.homes x ux
  have by' := rb.homes y uy
  let m := b.minus 14 (b.r (h y))
  have rm : RegRel c h s m := temp rb (j := 14) (by decide) (by decide) _ m.cf m.zf
  change RegRel c h s (exec m (.cmovB 14 13)) ∧ (exec m (.cmovB 14 13)).r 14 = _
  have cf : m.cf = decide (s.r x < s.r y) := by simp only [m, HW.minus, bx, by']
  simp only [exec, cf, decide_eq_true_eq]
  split
  · exact ⟨temp rm (j := 14) (by decide) (by decide) (m.r 13) m.cf m.zf, rfl⟩
  · exact ⟨rm, by rw [← bx, ← by']; rfl⟩

theorem correct {c : Call} {h : Homes} {s : State} {t : HW} {i : Instr}
    (ok : Valid h) (r : RegRel c h s t) (u : usedBy (.regs h) i = true)
    (a : Obj.safe c 6 s i) : RegRel c h (effect c.gp s i) (linear t (ops (.regs h) i)) ∧
    Flag s (linear t (ops (.regs h) i)) i := by
  cases i with
  | jmp => exact ⟨r, trivial⟩
  | bz j _ =>
    exact ⟨⟨r.sp, r.base, r.homes, r.saves, r.data, r.ret⟩,
      congrArg (fun v : Word => v == 0) (r.homes j u)⟩
  | basic b =>
    refine ⟨?_, trivial⟩
    cases b <;> simp only [usedBy, operands, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, Mode.has] at u
    case fence => exact r
    case li => exact assign ok r u _
    case add d x y =>
      simp only [effect, Obj.basic, ops, regOps, linear, List.foldl_cons, List.foldl_nil,
        exec, r.homes x u.2.1, r.homes y u.2.2, UInt64.mul_one]
      exact assign ok r u.1 _
    case sub d x y =>
      obtain ⟨rq, eq⟩ := subtract r u.2.1 u.2.2
      rw [effect, Obj.basic, ← eq]
      exact assign ok rq u.1 _
    all_goals
      simp only [Obj.safe] at a
      simp only [effect, Obj.basic, ops, regOps, linear, List.foldl_cons, List.foldl_nil, exec]
    case ld d x | ldw _ d x =>
      simp only [r.base, r.homes x u.2, HW.set, put, ite_true, UInt64.add_zero, UInt64.mul_one]
      simp only [State.addr, ite_true, Bool.false_eq_true, ite_false] at a ⊢
      rw [r.data.read a]
      exact assign ok (temp r (j := 14) (by decide) (by decide) _ t.cf t.zf) u.1 _
    case st x y | stw _ x y =>
      have := bound u.2
      simp only [r.base, r.homes x u.1, HW.set, put, ite_true, UInt64.add_zero, UInt64.mul_one,
        ite_eq_right (show h y ≠ 14 by omega), r.homes y u.2]
      exact store (temp r (j := 14) (by decide) (by decide) _ t.cf t.zf) a _

end FormLang.Machine.RegBody
