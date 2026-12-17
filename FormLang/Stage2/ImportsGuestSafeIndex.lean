import FormLang.Stage2.ImportsGuestSafeSys

/-! The indexing loop advances the physical frame cursor. These guards
also cover partial frames, duplicate names, bad bytes and exhausted input.
The selector and all RAM may initially be arbitrary. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {s : St} {base : Nat} {xs : Tickets}

abbrev Resolve := ∀ {ys t}, Ready ys t → Guard B.resolve t

private theorem startSys (a : Indexed base xs s) (root : Root s) (go : Resolve) :
    Guard (B.next_file.drop 5) s := by
  have charge := a.bound
  have size := root.1.2.1
  have cap : weight xs ≤ 786432 := by
    rw [← a.count]; exact Nat.le_trans a.total a.budget
  have room : s.regs R.heap + 5 * weight xs ≤ 15285760 := by rw [← a.count]; omega
  refine .assign trivial (.assign (by import_bounds) (.assign trivial (.assign trivial (.label ?_))))
  exact sys ⟨a.db,root,cap,room,rfl⟩ rfl rfl go

private theorem nextFile (a : Indexed base xs s) (root : Root s)
    (node : Node (s.regs R.heap) (s.regs R.node)) (go : Resolve)
    (loop : ∀ {t}, Indexed base xs t → t.regs R.p = s.regs R.p + 1 → Guard B.stem t) :
    Guard B.next_file s := by
  have layout := a.layout
  unfold Layout at layout
  have hi := a.hi
  have charge := a.charge
  have bound := a.bound
  have size := node.2.1
  refine .skip (by import_bounds) (.assign (by import_bounds) (.check ⟨trivial,trivial⟩ ?_))
  intro ok
  have lt : s.regs R.p + 1 < s.regs R.limit := Nat.lt_of_not_ge (of_decide_eq_false ok)
  let t := setReg (setReg s R.p (s.regs R.p + 1)) R.mode 1
  have step : Indexed base xs t := ⟨a.db,a.layout,Nat.le_succ_of_le a.lo,lt,a.budget,a.total,
    a.count,by change s.regs R.heap + 5 * (base + s.regs R.raw) ≤ 4800000 + 5 * (s.regs R.p + 1)
               omega,.inr root⟩
  exact .assign trivial (.branch (by import_bounds) (fun _ => loop step rfl) (fun _ => startSys step root go))

private theorem stem (a : Indexed base xs s) (go : Resolve) : Guard B.stem s := by
  induction fuel : 4797152 - s.regs R.p using Nat.strongRecOn generalizing s xs with
  | ind fuel ih =>
    let t := setReg (setReg s R.start (s.regs R.p)) R.stop (s.regs R.limit)
    have cur : Indexed base xs t :=
      ⟨a.db,a.layout,a.lo,a.hi,a.budget,a.total,a.count,a.charge,a.phase⟩
    have layout := a.layout
    unfold Layout at layout
    have lo := a.lo
    have hi := a.hi
    have cap := a.bound
    refine .assign trivial (.assign trivial (.label (intern (s := t) a.db rfl
      (show 5000 < s.regs R.p by omega) hi (show s.regs R.limit ≤ 4797152 by omega)
      (show s.regs R.heap + 5 * (s.regs R.limit - s.regs R.p) ≤ 15285765 by omega) ?_ ?_)))
    · intro u x lt _
      have start : u.regs R.start < u.regs R.p := by rw [x.start]; exact x.pos
      refine indexedName (cur.name x lt) x.node start ?_
      intro ys v y root node adv
      refine nextFile y root node go ?_
      intro w z eq
      have moved : s.regs R.p < u.regs R.p := x.pos
      exact ih (4797152 - w.regs R.p) (by omega) z rfl
    · intro u _ eq impossible
      exact False.elim ((Nat.ne_of_lt impossible) eq)

private theorem init (layout : Layout base (s.regs R.limit)) (p : s.regs R.p = base)
    (heap : s.regs R.heap = 4800000) (zero : s.mem 5000 = 0)
    (budget : s.regs R.budget ≤ 786432) (go : Resolve) : Guard B.init s := by
  have db : Heap true (s.regs R.limit) (s.regs R.heap) s.mem [] := by
    rw [heap]; exact .empty zero
  have lt : s.regs R.p < s.regs R.limit := by unfold Layout at layout; omega
  have charge : s.regs R.heap + 5 * (base + 0) ≤ 4800000 + 5 * s.regs R.p := by omega
  exact .assign trivial (.assign trivial (.label (stem ⟨db,layout,Nat.le_of_eq p.symm,lt,
    budget,Nat.zero_le _,rfl,charge,.inl rfl⟩ go)))

theorem index (go : Resolve) (s : St) : Guard B.entry s := by
  iterate 3 refine .store ⟨trivial,trivial,?_⟩ ?_
            · change _ < LinuxSeed.guestWords; import_bounds
  iterate 4 refine .assign trivial ?_
  refine .branch (by import_bounds) ?_ ?_
  · exact fun _ => init (base := 524288) (.inl ⟨rfl,rfl⟩) rfl rfl rfl
      (show 131072 ≤ 786432 by decide) go
  intro _
  iterate 3 refine .assign trivial ?_
  exact .label (init (base := 2700000) (.inr ⟨rfl,rfl⟩) rfl rfl rfl (Nat.le_refl _) go)

end FormLang.Stage2.ImportsGuest.Safety
