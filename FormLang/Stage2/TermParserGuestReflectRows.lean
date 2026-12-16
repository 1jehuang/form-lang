import FormLang.Stage2.TermParserGuestReflectFields

/-!
# The counted row scan and the two closing loops

The `pc < [4996]` edge is forced by the remaining input length. At the
last row `pc` is exactly that saved count. After NIL the guest subtracts
a full width per APPLY, then closes all seven lambdas.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open SelfHost SelfHost.Stage1 TermQuote

variable {s t u a : St} {xs : List Nat} {rs : List (List Nat)} {k : Nat}

theorem run_rows (h : Inv a xs s) (ok : Success B.image_row s u) (credit : Credit s 0)
    (base : 8000000 ≤ a.regs R.base) (pos : 0 < a.regs R.width) (nonempty : 0 < rs.length)
    (sizes : ∀ r ∈ rs, r.length = a.regs R.width) (fits : ∀ w ∈ rs.flatten, w < 2^64)
    (input : At a.mem (a.regs R.base + s.regs R.pc) rs.flatten)
    (remaining : s.regs R.pc + rs.flatten.length = a.mem 4996) :
    ∃ t, Success B.next_row t u ∧ Inv a (xs ++ rs.flatMap row) t ∧ t.regs R.pc = a.mem 4996 ∧
      t.regs R.n = s.regs R.n + (2 + 2*a.regs R.width)*rs.length +
        2*(rs.flatten.map significant).sum ∧ t.regs R.n ≤ a.regs R.budget := by
  induction rs generalizing xs s with
  | nil => exact False.elim (Nat.not_lt_zero _ nonempty)
  | cons ws rs ih =>
    rw [List.flatten_cons] at fits input remaining
    rw [List.length_append] at remaining
    obtain ⟨first,rest⟩ := At_append.mp input
    obtain ⟨r,next,inv,pc,n,prepaid,bound⟩ := run_row h ok credit base first
      (fun w hw => fits w (List.mem_append_left _ hw)) (sizes ws (.head _)) pos
    have left : r.regs R.pc + rs.flatten.length = a.mem 4996 := by omega
    rw [List.flatMap_cons,← List.append_assoc,List.length_cons,Nat.mul_succ,
      List.flatten_cons,List.map_append,List.sum_append]
    by_cases empty : rs = []
    · subst rs
      rw [List.flatMap_nil,List.append_nil]
      refine ⟨r,next,inv,left,?_,bound⟩
      simp only [List.length_nil,List.flatten_nil,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.zero_add,
        Nat.add_zero,n]
    have sizes' : ∀ r ∈ rs, r.length = a.regs R.width := fun r hr => sizes r (.tail _ hr)
    have more : 0 < rs.length := List.length_pos_iff.mpr empty
    have words : 0 < rs.flatten.length := by rw [pc_end sizes']; exact Nat.mul_pos more pos
    have again : r.regs R.pc < r.mem 4996 := by rw [inv.count]; omega
    have run : Success B.image_row r u := next.after (.yes (decide_eq_true again) .refl)
    have tail : At a.mem (a.regs R.base + r.regs R.pc) rs.flatten := by
      rw [pc,← Nat.add_assoc]; exact rest
    obtain ⟨t,done,post,endpc,n',limit⟩ := ih inv run prepaid more sizes'
      (fun w hw => fits w (List.mem_append_right _ hw)) tail left
    exact ⟨t,done,post,endpc,by omega,limit⟩

private theorem apply_rows (h : Inv a xs s) (pos : 0 < a.regs R.width)
    (pc : s.regs R.pc = (k+1)*a.regs R.width) :
    ∃ t, Run B.apply_row s B.wrap_image t ∧ Inv a (xs ++ copies 6 (k+1)) t ∧
      t.regs R.ch = 7 ∧ t.regs R.n = s.regs R.n := by
  induction k generalizing s xs
  all_goals
    let r := setReg (put s [6,0]) R.pc (s.regs R.pc - s.regs R.width)
    have inv : Inv a (xs ++ [6,0]) r := (h.append _).same (by constructor <;> rfl) rfl rfl
    rw [Nat.succ_mul] at pc
    have widthEq := h.width
  case zero =>
    rw [Nat.zero_mul] at pc
    have done : ¬s.regs R.pc - s.regs R.width ≠ 0 := by omega
    let t := setReg r R.ch 7
    have path : Run B.apply_row s B.wrap_image t := .store (.store (.assign (.assign
      (.no (decide_eq_false done) (.assign (.label .refl))))))
    exact ⟨t,path,inv.same (by constructor <;> rfl) rfl rfl,rfl,rfl⟩
  case succ k ih =>
    have more : 0 < (k+1)*a.regs R.width := Nat.mul_pos (Nat.succ_pos _) pos
    have again : s.regs R.pc - s.regs R.width ≠ 0 := by omega
    have path : Run B.apply_row s B.apply_row r :=
      .store (.store (.assign (.assign (.yes (decide_eq_true again) .refl))))
    have dec : r.regs R.pc = (k+1)*a.regs R.width := by
      change s.regs R.pc - s.regs R.width = _; omega
    obtain ⟨t,run,post,ch,n⟩ := ih inv dec
    rw [copies_succ,← List.append_assoc]
    exact ⟨t,path.trans run,post,ch,n⟩

/-- Only the token increment, depth reset, and jump to `after_atom` remain. -/
def afterWrap : Cursor := B.wrap_image.drop 5

private theorem closes (h : Inv a xs s) (ch : s.regs R.ch = k+1) :
    ∃ t, Run B.wrap_image s afterWrap t ∧ Inv a (xs ++ copies 5 (k+1)) t ∧
      t.regs R.n = s.regs R.n := by
  induction k generalizing s xs
  all_goals
    let r := setReg (put s [5,0]) R.ch (s.regs R.ch - 1)
    have inv : Inv a (xs ++ [5,0]) r := (h.append _).same (by constructor <;> rfl) rfl rfl
  case zero =>
    have done : ¬s.regs R.ch - 1 ≠ 0 := by omega
    have path : Run B.wrap_image s afterWrap r :=
      .store (.store (.assign (.assign (.no (decide_eq_false done) .refl))))
    exact ⟨r,path,inv,rfl⟩
  case succ k ih =>
    have nz : s.regs R.ch - 1 ≠ 0 := by omega
    have path : Run B.wrap_image s B.wrap_image r :=
      .store (.store (.assign (.assign (.yes (decide_eq_true nz) .refl))))
    obtain ⟨t,run,post,n⟩ := ih inv (show s.regs R.ch - 1 = k+1 by omega)
    rw [copies_succ,← List.append_assoc]
    exact ⟨t,path.trans run,post,n⟩

theorem run_footer (h : Inv a xs s) (ok : Success B.next_row s u)
    (pos : 0 < a.regs R.width) (nonempty : 0 < k) (size : a.mem 4996 = k * a.regs R.width)
    (pc : s.regs R.pc = a.mem 4996) :
    ∃ t, Success afterWrap t u ∧ Inv a (xs ++ footer k) t ∧ t.regs R.n = s.regs R.n := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ nonempty)
  | succ k =>
    have done : ¬s.regs R.pc < s.mem 4996 := by rw [h.count,pc]; exact Nat.lt_irrefl _
    have path : Run B.next_row s B.apply_row (put s [1,1]) :=
      .no (decide_eq_false done) (.store (.store (.assign (.label .refl))))
    obtain ⟨r,run,inv,ch,n⟩ := apply_rows (k := k) (h.append [1,1]) pos (pc.trans size)
    obtain ⟨t,wrap,post,n'⟩ := closes (k := 6) inv ch
    rw [footer,← List.append_assoc,← List.append_assoc]
    exact ⟨t,ok.after (path.trans (run.trans wrap)),post,n'.trans n⟩

end FormLang.Stage2.TermParserGuest.Reflection
