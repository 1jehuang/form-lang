import FormLang.Stage2.TermParserGuestReflectBits

/-!
# Emitting each argument of a reflected row

The row has already reserved two actions per field. A nonzero word adds
two per significant bit. On every iteration the budget and the remaining
reservation imply that `base + pc` is outside the emitted prefix.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open SelfHost SelfHost.Stage1 TermQuote

variable {a s t u : St} {xs ws : List Nat} {k w : Nat}

private def nextField : Cursor := B.apply_bit.drop 5

private theorem applies (h : Inv a xs s) (ch : s.regs R.ch = k+1) :
    ∃ t, Run B.apply_bit s nextField t ∧ Inv a (xs ++ copies 6 (k+1)) t ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.slot = s.regs R.slot ∧ t.regs R.n = s.regs R.n := by
  induction k generalizing s xs
  all_goals
    let r := setReg (put s [6,0]) R.ch (s.regs R.ch - 1)
    have inv : Inv a (xs ++ [6,0]) r := (h.append _).same (by constructor <;> rfl) rfl rfl
  case zero =>
    have done : ¬s.regs R.ch - 1 ≠ 0 := by omega
    have path : Run B.apply_bit s nextField r :=
      .store (.store (.assign (.assign (.no (decide_eq_false done) .refl))))
    exact ⟨r,path,inv,rfl,rfl,rfl⟩
  case succ k ih =>
    have nz : s.regs R.ch - 1 ≠ 0 := by omega
    have path : Run B.apply_bit s B.apply_bit r :=
      .store (.store (.assign (.assign (.yes (decide_eq_true nz) .refl))))
    obtain ⟨t,run,post,pc,slot,n⟩ := ih inv (show s.regs R.ch - 1 = k+1 by omega)
    rw [copies_succ,← List.append_assoc]
    exact ⟨t,path.trans run,post,pc,slot,n⟩

private theorem finish_field (h : Inv a xs s) (ch : s.regs R.ch = k) :
    ∃ t, Run B.emit_zero s nextField t ∧ Inv a (xs ++ [1,3] ++ copies 6 (k+1)) t ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.slot = s.regs R.slot ∧ t.regs R.n = s.regs R.n := by
  let r := setReg (put s [1,3]) R.ch (s.regs R.ch + 1)
  have path : Run B.emit_zero s B.apply_bit r := .store (.store (.assign (.assign (.label .refl))))
  have inv : Inv a (xs ++ [1,3]) r := (h.append _).same (by constructor <;> rfl) rfl rfl
  obtain ⟨t,run,post,pc,slot,n⟩ := applies inv (congrArg (·+1) ch)
  exact ⟨t,path.trans run,post,pc,slot,n⟩

private def fieldAt (k : Nat) : Cursor := if k = 0 then B.next_row else B.image_field

private theorem step_slot (slot : s.regs R.slot = k+1) :
    Run nextField s (fieldAt k) (setReg s R.slot (s.regs R.slot - 1)) := by
  cases k with
  | zero =>
    have done : ¬s.regs R.slot - 1 ≠ 0 := by omega
    exact .assign (.no (decide_eq_false done) .refl)
  | succ k =>
    have more : s.regs R.slot - 1 ≠ 0 := by omega
    exact .assign (.yes (decide_eq_true more) .refl)

private theorem one_field (h : Inv a xs s) (ok : Success B.image_field s u)
    (read : s.mem (s.regs R.base + s.regs R.pc) = w)
    (slot : s.regs R.slot = k+1) (credit : Credit s (k+1)) (bound : s.regs R.n ≤ a.regs R.budget) :
    ∃ t, Success (fieldAt k) t u ∧ Inv a (xs ++ field w) t ∧ t.regs R.pc = s.regs R.pc+1 ∧
      t.regs R.slot = k ∧ t.regs R.n = s.regs R.n + 2*(digits w).length ∧
      Credit t k ∧ t.regs R.n ≤ a.regs R.budget := by
  obtain ⟨r,next,inv,ch,pc,sl,n,room⟩ := bit_variables h ok read bound
  obtain ⟨v,run,post,pc',sl',n'⟩ := finish_field inv ch
  let t := setReg v R.slot (v.regs R.slot - 1)
  have left := sl'.trans (sl.trans slot)
  have out : Inv a (xs ++ field w) t := by
    rw [field,← List.append_assoc,← List.append_assoc]
    exact post.same (by constructor <;> rfl) rfl rfl
  have n'' : t.regs R.n = s.regs R.n + 2*(digits w).length := n'.trans n
  refine ⟨t,next.after (run.trans (step_slot left)),out,pc'.trans pc,?_,n'',?_,n'.symm ▸ room⟩
  · change v.regs R.slot - 1 = k; omega
  · unfold Credit at credit ⊢
    rw [out.out,List.length_append,field_length,n'']
    rw [h.out] at credit
    omega

private theorem fields_loop (h : Inv a xs s) (ok : Success (fieldAt ws.length) s u)
    (base : 8000000 ≤ a.regs R.base) (input : At a.mem (a.regs R.base + s.regs R.pc) ws)
    (fits : ∀ w ∈ ws, w < 2^64) (slot : s.regs R.slot = ws.length)
    (credit : Credit s ws.length) (bound : s.regs R.n ≤ a.regs R.budget) :
    ∃ t, Success B.next_row t u ∧ Inv a (xs ++ ws.flatMap field) t ∧
      t.regs R.pc = s.regs R.pc + ws.length ∧ t.regs R.n = s.regs R.n + 2*(ws.map significant).sum ∧
      Credit t 0 ∧ t.regs R.n ≤ a.regs R.budget := by
  induction ws generalizing s xs with
  | nil =>
    rw [List.flatMap_nil,List.append_nil]
    exact ⟨s,ok,h,rfl,rfl,credit,bound⟩
  | cons w ws ih =>
    obtain ⟨here,rest⟩ := At_cons.mp input
    have read := (h.read credit bound base).trans here
    obtain ⟨r,next,inv,pc,sl,n,prepaid,room⟩ := one_field h ok read slot credit bound
    have tail : At a.mem (a.regs R.base + r.regs R.pc) ws := by
      rw [pc,← Nat.add_assoc]; exact rest
    obtain ⟨t,done,post,pc',n',credit',bound'⟩ := ih inv next tail
      (fun x hx => fits x (.tail _ hx)) sl prepaid room
    rw [List.flatMap_cons,← List.append_assoc]
    refine ⟨t,done,post,?_,?_,credit',bound'⟩
    · rw [List.length_cons]; omega
    · rw [digits_length (fits w (.head _))] at n
      rw [List.map_cons,List.sum_cons]; omega

/-- Reserve the row including its tail APPLY before releasing the first
field load. A `width`-sized slice consumes precisely this many cells. -/
private theorem enter_row (h : Inv a xs s) (ok : Success B.image_row s u) (credit : Credit s 0) :
    ∃ t, Success B.image_field t u ∧ Inv a (xs ++ [1,2]) t ∧ t.regs R.pc = s.regs R.pc ∧
      t.regs R.slot = a.regs R.width ∧ t.regs R.n = s.regs R.n + (2 + 2*a.regs R.width) ∧
      Credit t (a.regs R.width) ∧ t.regs R.n ≤ a.regs R.budget := by
  let w := s.regs R.width
  let r := setReg s R.n (s.regs R.n + 2 + w + w)
  have inv : Inv a xs r := h.same (by constructor <;> rfl) rfl rfl
  have path : Run B.image_row s B.row_start r := .assign .refl
  obtain ⟨bound,next⟩ := inv.check (ok.after path)
  let t := setReg (put r [1,2]) R.slot w
  have done : Success B.image_field t u := next.after (.store (.store (.assign (.assign (.label .refl)))))
  have widthEq : w = a.regs R.width := h.width
  refine ⟨t,done,(inv.append _).same (by constructor <;> rfl) rfl rfl,rfl,widthEq,?_,?_,bound⟩
  · change s.regs R.n + 2 + w + w = _; omega
  · unfold Credit at credit
    change s.regs R.out + 2 + _ ≤ 1048577 + 2*(s.regs R.n + 2 + w + w)
    omega

theorem run_row (h : Inv a xs s) (ok : Success B.image_row s u) (credit : Credit s 0)
    (base : 8000000 ≤ a.regs R.base) (input : At a.mem (a.regs R.base + s.regs R.pc) ws)
    (fits : ∀ w ∈ ws, w < 2^64) (size : ws.length = a.regs R.width) (pos : 0 < a.regs R.width) :
    ∃ t, Success B.next_row t u ∧ Inv a (xs ++ row ws) t ∧
      t.regs R.pc = s.regs R.pc + ws.length ∧
      t.regs R.n = s.regs R.n + (2 + 2*a.regs R.width) + 2*(ws.map significant).sum ∧
      Credit t 0 ∧ t.regs R.n ≤ a.regs R.budget := by
  obtain ⟨r,next,inv,pc,slot,n,prepaid,bound⟩ := enter_row h ok credit
  have live : Success (fieldAt ws.length) r u := by
    rw [fieldAt,ite_eq_right (by omega)]; exact next
  rw [← pc] at input
  obtain ⟨t,done,post,pc',n',credit',bound'⟩ := fields_loop inv live base input fits
    (slot.trans size.symm) (size.symm ▸ prepaid) bound
  rw [row,← List.append_assoc]
  exact ⟨t,done,post,by rw [pc',pc],by rw [n',n],credit',bound'⟩

end FormLang.Stage2.TermParserGuest.Reflection
