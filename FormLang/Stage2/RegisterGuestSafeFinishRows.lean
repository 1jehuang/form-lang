import FormLang.Stage2.RegisterGuestSafeFinishDigits

/-! Serialization consumes exactly four words per nonterminal row. The
symbolic jump patches modify only the current row, before printing any
of its fields. Unresolved references go to the safe end of the program. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Finish

variable {heap p field : Nat} {s : St}

private def Continue (heap p : Nat) := ∀ {s}, Live heap p s → s.regs R.p = p → Guard B.row s

private theorem fields (left : Nat) (lo : p ≤ field) (count : field + left = p + 3)
    (next : Continue heap (p+4)) : Printed heap (p+4) p field := by
  induction left generalizing field with
  | zero =>
    intro s h
    have ⟨page,hp,hf⟩ := h
    have := page.hi
    have := page.pc_hi
    have miss : s.regs R.field + 1 ≠ s.regs R.p := by omega
    have done : s.regs R.field + 1 = s.regs R.p + 4 := by omega
    exact .assign (by reg_bounds) (.no (l := .row) ⟨trivial,trivial⟩ (decide_eq_false miss)
      (.yes (l := .advance) (by reg_bounds) (decide_eq_true done)
        (.assign trivial (.jump (l := .row) (next page (done.trans (congrArg (· + 4) hp)))))))
  | succ left ih =>
    intro s h
    have ⟨page,hp,hf⟩ := h
    have := page.hi
    have := page.pc_hi
    have miss : s.regs R.field + 1 ≠ s.regs R.p := by omega
    have more : s.regs R.field + 1 ≠ s.regs R.p + 4 := by omega
    refine .assign (by reg_bounds) (.no (l := .row) ⟨trivial,trivial⟩ (decide_eq_false miss)
      (.no (l := .advance) (by reg_bounds) (decide_eq_false more) ?_))
    exact .assign (by reg_bounds) (.jump (l := .space) (.assign trivial (.label
      (separate ⟨page,hp,congrArg (· + 1) hf⟩ (ih (by omega) (by omega))))))

private theorem opcode (next : Continue heap (p+4)) (page : Live heap (p+4) s)
    (here : s.regs R.p = p) : Guard B.opcode s := by
  have := page.hi
  have := page.pc_hi
  exact .assign trivial (.assign (by reg_bounds) (.assign trivial (.jump (l := .separate)
    (separate ⟨page,here,here⟩ (fields 3 (Nat.le_refl _) rfl next)))))

private theorem resolve (next : Continue heap (p+4)) (page : Live heap (p+4) s)
    (here : s.regs R.p = p) (lo : 10000 ≤ p) (small : s.regs R.target ≤ 75536) :
    Guard B.forward s ∧ Guard B.backward s := by
  have := page.hi
  have := page.pc_hi
  have after (x y : Nat) : Live heap (p+4) (store (store s (s.regs R.p+1) x) (s.regs R.p+2) y) :=
    (page.put (a := s.regs R.p+1) (v := x) (by omega) (by omega) (.inl (by omega))).put
      (by omega) (by omega) (.inl (by omega))
  constructor
  · exact .store (by reg_bounds) (.store (by reg_bounds)
      (.jump (l := .opcode) (opcode next (after _ _) here)))
  · exact .store (by reg_bounds) (.store (by reg_bounds) (.label (opcode next (after _ _) here)))

private theorem advance (page : Live heap p s) (here : s.regs R.p = p)
    (more : p + 4 ≤ s.regs R.pc) (next : Continue heap (p+4)) : Guard (B.row.drop 1) s := by
  have := page.pc_hi
  have tail : Live heap (p+4) s := by
    refine ⟨page.heap_hi,page.labels,?_,page.powers,Nat.le_trans page.lo (Nat.le_add_right _ _),
      more,page.pc_hi,?_,page.pc_align,page.cursor_lo,page.limit⟩
    · exact fun a ha => page.rows a (by omega)
    · have := page.align; omega
  refine .branch (l := .opcode) (by reg_bounds) (fun _ => opcode next tail here) ?_
  intro hit
  have tag : s.mem p = 7 := by
    rw [← here]
    exact Classical.byContradiction (of_decide_eq_false hit)
  have valid := page.rows p (Nat.le_refl _) (by omega) page.align tag
  refine .assign (by reg_bounds) (.branch (l := .opcode) ⟨trivial,trivial⟩
    (fun _ => opcode next tail here) ?_)
  intro miss
  have nz : s.mem (s.regs R.p + 1) ≠ 0 := of_decide_eq_false miss
  rw [here] at nz
  have node := valid.resolve_left nz
  have target : s.mem (s.mem (s.regs R.p + 1) + 4) ≤ 75536 := by
    rw [here]; exact page.labels _ node
  let t := setReg s R.name (s.mem (s.regs R.p + 1))
  let u := setReg t R.target (s.mem (t.regs R.name + 4))
  have name : t.regs R.name + 5 ≤ heap := by
    change s.mem (s.regs R.p + 1) + 5 ≤ heap
    rw [here]; exact node.2.1
  have := page.heap_hi
  change Guard (.scalar _ :: _) t
  have paths := resolve (s := u) next tail here page.lo target
  exact .assign (by reg_bounds) (.skip ⟨trivial,trivial⟩
    (.branch (l := .backward) ⟨trivial,trivial⟩ (fun _ => paths.2) (fun _ => paths.1)))

private theorem rows {p : Nat} {s : St} (page : Live heap p s) (here : s.regs R.p = p) :
    Guard B.row s := by
  refine .branch (l := .publish) ⟨trivial,trivial⟩
    (fun _ => .store (by reg_bounds) (.label .halt)) ?_
  intro miss
  have ne : s.regs R.p ≠ s.regs R.pc := of_decide_eq_false miss
  have := page.align
  have := page.pc_align
  have := page.hi
  have more : p + 4 ≤ s.regs R.pc := by omega
  apply advance page here more
  intro u there pos
  exact rows there pos
termination_by 75536 - p
decreasing_by
  have := page.pc_hi
  omega

private theorem count : Printed heap 10000 10000 9999 := by
  intro s h
  have ⟨page,hp,hf⟩ := h
  have done : s.regs R.field + 1 = s.regs R.p := by omega
  exact .assign (by reg_bounds) (.yes (l := .row) ⟨trivial,trivial⟩ (decide_eq_true done) (rows page hp))

theorem header (h : FinishStart heap s) (powers : Emit.Powers s.mem) : Guard B.header s := by
  have := h.space
  have := h.pc_hi
  have page : Page heap 10000 (s.regs R.pc) (s.regs R.cursor) (s.regs R.cursor + 131072) s.mem :=
    ⟨h.heap_hi,h.labels,h.code,powers,Nat.le_refl _,h.pc_lo,h.pc_hi,by decide,h.pc_align,
      h.cursor,by omega⟩
  have put := page.put (a := 524285) (v := s.regs R.cursor - 1048576)
    (by decide) (by decide) (.inr (by omega))
  have started := put.push (v := 65) (by omega)
  refine .store (by reg_bounds) (.assign (by reg_bounds) (.store (by reg_bounds)
    (.assign (by reg_bounds) (.assign trivial (.assign trivial (.assign ⟨trivial,trivial⟩ ?_))))))
  exact .jump (l := .space) (.assign trivial (.label (separate ⟨started,rfl,rfl⟩ count)))

end FormLang.Stage2.RegisterGuest.Safety.Finish
