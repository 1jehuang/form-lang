import FormLang.Architecture.ServiceResidentPrimePath
import FormLang.Architecture.ServiceResidentPrimeBound

/-! Control and stack cuts of the fixed projected CALL and ring startup. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

variable {s t u v : S} {n m : Nat}

private def Cuts (s t : S) (n : Nat) : Prop :=
  ∀ k, k < n → Text (image s.mem) → Text (image t.mem) →
    ∃ u v, run k s = some u ∧ run k t = some v ∧ u.pc = v.pc ∧ u.sp = v.sp

private theorem singleton (p : s.pc = t.pc) (q : s.sp = t.sp) : Cuts s t 1 := by
  intro k lt _ _
  have : k = 0 := by omega
  subst k
  exact ⟨s,t,rfl,rfl,p,q⟩

private theorem advance {op : Op} {len pc : Nat}
    (f : ∀ {x}, Text x → fetch x pc = some (op,len))
    (p : s.pc = pc) (q : t.pc = pc) (ne : pc ≠ 0x11e1e2) (sp : s.sp = t.sp)
    (a : Safe s op) (b : Safe t op) (rest : Cuts (act op len s) (act op len t) n) :
    Cuts s t (n+1) := by
  intro k lt x y
  cases k with
  | zero => exact ⟨s,t,rfl,rfl,p.trans q.symm,sp⟩
  | succ k =>
    rw [run, run, step, step, p, q, ite_eq_right ne, ite_eq_right ne, f x, f y]
    exact rest k (Nat.lt_of_succ_lt_succ lt) ((a.keeps len).text x) ((b.keeps len).text y)

private theorem appendCuts (l : Cuts s t n) (p : Path s u n) (q : Path t v n)
    (r : Cuts u v m) : Cuts s t (n+m) := by
  intro k lt a b
  by_cases h : k < n
  · exact l k h a b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  obtain ⟨_,x,_,ha,_⟩ := p.prefix_run a n (Nat.le_refl _)
  obtain ⟨_,y,_,hb,_⟩ := q.prefix_run b n (Nat.le_refl _)
  rw [p.run_eq a] at x
  rw [q.run_eq b] at y
  cases x
  cases y
  rw [run_add, run_add n j t, p.run_eq a, q.run_eq b]
  exact r j (Nat.lt_of_add_lt_add_left lt) ha hb

private theorem entryCuts (p : s.pc = 0x1003d5) (q : t.pc = 0x1003d5)
    (a : s.sp = 0x11b020) (b : t.sp = 0x11b020) : Cuts s t 5 := by
  refine advance at_1003d5 p q (by decide) (a.trans b.symm)
    (by change sub s.sp 8 = _; rw [a]; rfl) (by change sub t.sp 8 = _; rw [b]; rfl) ?_
  refine advance at_11e160 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (by simp only [act, a, b]) trivial trivial ?_
  refine advance at_11e165 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (by simp only [act, a, b]) trivial trivial ?_
  refine advance at_11e16a (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (by simp only [act, a, b]) trivial trivial ?_
  exact singleton (by simp only [act, p, q]) (by simp only [act, a, b])

private theorem clearCuts (s t : S) (i : Nat) (lt : i < 256) :
    Cuts (clearing s i) (clearing t i) 5 := by
  have p : (clearing s i).pc = 0x11e180 := ite_eq_right (Nat.ne_of_lt lt)
  have q : (clearing t i).pc = 0x11e180 := ite_eq_right (Nat.ne_of_lt lt)
  refine advance at_11e180 p q (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) (clear_stores s i lt).1 (clear_stores t i lt).1 ?_
  refine advance at_11e187 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e18b (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) (clear_stores s i lt).2 (clear_stores t i lt).2 ?_
  refine advance at_11e193 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  exact singleton (by simp only [act, p, q]) (Eq.trans (b := 0x11b018) rfl rfl)

private theorem middleCuts (s t : S) : Cuts (clearing s 256) (clearing t 256) 5 := by
  refine advance at_11e19b rfl rfl (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) (by exact .inr ⟨⟨by decide,by decide⟩,by decide⟩) (by exact .inr ⟨⟨by decide,by decide⟩,by decide⟩) ?_
  refine advance at_11e1a7 rfl rfl (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1ac rfl rfl (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1ae rfl rfl (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  exact singleton (Eq.trans (b := 0x11e1b5) rfl rfl) (Eq.trans (b := 0x11b018) rfl rfl)

private theorem linkCuts (s t : S) (i : Nat) (lt : i < 16) :
    Cuts (linking s i) (linking t i) 8 := by
  have p : (linking s i).pc = 0x11e1c0 := ite_eq_right (Nat.ne_of_lt lt)
  have q : (linking t i).pc = 0x11e1c0 := ite_eq_right (Nat.ne_of_lt lt)
  refine advance at_11e1c0 p q (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1c3 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1c7 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1c9 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1cc (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  refine advance at_11e1d4 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) (link_store s i lt) (link_store t i lt) ?_
  refine advance at_11e1d8 (by simp only [act, p]) (by simp only [act, q]) (by decide)
    (Eq.trans (b := 0x11b018) rfl rfl) trivial trivial ?_
  exact singleton (by simp only [act, p, q]) (Eq.trans (b := 0x11b018) rfl rfl)

private theorem loopCuts (x y : Nat → S) (width limit : Nat)
    (px : ∀ i, i < limit → Path (x i) (x (i+1)) width)
    (py : ∀ i, i < limit → Path (y i) (y (i+1)) width)
    (body : ∀ i, i < limit → Cuts (x i) (y i) width) :
    Cuts (x 0) (y 0) (width*limit) := by
  suffices ∀ i j, i+j = limit → Cuts (x i) (y i) (width*j) from this 0 limit (Nat.zero_add _)
  intro i j
  induction j generalizing i with
  | zero => intro _ k lt; simp at lt
  | succ j ih =>
    intro eq
    have lt : i < limit := by omega
    rw [Nat.mul_succ, Nat.add_comm]
    exact appendCuts (body i lt) (px i lt) (py i lt) (ih (i+1) (by omega))

theorem synchronized {s t : S} (pc : s.pc = 0x1003d5) (pc2 : t.pc = 0x1003d5)
    (sp : s.sp = 0x11b020) (sp2 : t.sp = 0x11b020)
    (a : Text (image s.mem)) (b : Text (image t.mem)) (k : Nat) (le : k ≤ 1419) :
    ∃ u v, run k s = some u ∧ run k t = some v ∧ u.pc = v.pc ∧ u.sp = v.sp := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact ⟨finish s, finish t, (path s pc sp).run_eq a, (path t pc2 sp2).run_eq b, rfl, rfl⟩
  have c := loopCuts (clearing s) (clearing t) 5 256 (clear_one s) (clear_one t) (clearCuts s t)
  have l := loopCuts (linking s) (linking t) 8 16 (link_one s) (link_one t) (linkCuts s t)
  have cuts : Cuts s t 1419 :=
    appendCuts (entryCuts pc pc2 sp sp2) (begin_run s pc sp) (begin_run t pc2 sp2)
      (appendCuts c (cleared_path s 256 (Nat.le_refl _)) (cleared_path t 256 (Nat.le_refl _))
        (appendCuts (middleCuts s t) (middle s) (middle t)
          (appendCuts l (linked_path s 16 (Nat.le_refl _)) (linked_path t 16 (Nat.le_refl _)) (singleton rfl rfl))))
  exact cuts k lt a b

#print axioms synchronized
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
