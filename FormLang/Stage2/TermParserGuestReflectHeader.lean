import FormLang.Stage2.TermParserGuestReflectMemory

/-!
# Selecting a copied span and opening its closed fold

The operand and the count are loads from the actual guest state. The
header prepays the final NIL and seven closes in addition to the actions
it immediately writes, even for the one-byte row grammar.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open TermQuote SelfHost SelfHost.Stage1

variable {s t u a : St} {xs : List Nat} {i : Nat} {snap : Snapshot}

/-- The two selector-dependent registers, leaving all grammar registers
unchanged. The concrete branch may also overwrite scratch registers. -/
def params (s : St) (i : Nat) := setReg (setReg s R.width (width i)) R.base (base i)

private theorem select (arg : s.mem (s.regs R.tok+1) = i) :
    ∃ t, Run B.reflect s B.bind_fold t ∧ Keep (params s i) t ∧ t.mem = s.mem ∧
      t.regs R.val = i ∧ t.regs R.n = s.regs R.n ∧ t.regs R.out = s.regs R.out := by
  let x := setReg s R.val (s.mem (s.regs R.tok+1))
  let y := setReg (setReg x R.width 4) R.base 8000000
  let z := setReg (setReg y R.width 1) R.base 8600000
  match i with
  | 0 =>
    exact ⟨y,.assign (.assign (.assign (.yes (decide_eq_true arg) .refl))),
      by constructor <;> rfl,rfl,arg,rfl,rfl⟩
  | 1 =>
    have nz : s.mem (s.regs R.tok+1) ≠ 0 := by omega
    exact ⟨z,.assign (.assign (.assign (.no (decide_eq_false nz) (.assign (.assign
      (.yes (decide_eq_true arg) .refl)))))),by constructor <;> rfl,rfl,arg,rfl,rfl⟩
  | _+2 =>
    have nz : s.mem (s.regs R.tok+1) ≠ 0 := by omega
    have ne : s.mem (s.regs R.tok+1) ≠ 1 := by omega
    exact ⟨setReg z R.base 8800000,.assign (.assign (.assign (.no (decide_eq_false nz)
      (.assign (.assign (.no (decide_eq_false ne) (.assign (.label .refl)))))))),
      by constructor <;> rfl,rfl,arg,rfl,rfl⟩

structure Selected (s a : St) (snap : Snapshot) (i : Nat) : Prop where
  regs : Keep (params s i) a
  out : a.regs R.out = s.regs R.out
  n : a.regs R.n = s.regs R.n + (31 + 3*width i)
  frame : ∀ k, k ≠ 4996 → a.mem k = s.mem k
  count : a.mem 4996 = (rows snap i).flatten.length
  input : At a.mem (a.regs R.base) (rows snap i).flatten

theorem start (ok : Success B.reflect s u) (arg : s.mem (s.regs R.tok+1) = i)
    (copy : Copied s.mem snap i) : ∃ a, Success B.fold_start a u ∧ Selected s a snap i := by
  obtain ⟨t,run,regs,mem,val,n,out⟩ := select arg
  let saved := store t 4996 (t.mem (4999 - t.regs R.val))
  let w := t.regs R.width
  let a := setReg saved R.n (t.regs R.n + 31 + w + w + w)
  have path : Run B.bind_fold t B.fold_start a := .store (.assign .refl)
  have widthEq : w = width i := regs.width
  have f (k : Nat) (ne : k ≠ 4996) : a.mem k = s.mem k :=
    (ite_eq_right ne).trans (congrFun mem k)
  refine ⟨a,ok.after (run.trans path),regs.trans (by constructor <;> rfl),out,?_,f,?_,?_⟩
  · change t.regs R.n + 31 + w + w + w = _
    omega
  · change t.mem (4999 - t.regs R.val) = _
    rw [val,mem,copy.count,copy.ready.rows_exact.1]
  · have eq : a.regs R.base = base i := regs.base
    have lo : 8000000 ≤ base i := by unfold base; split <;> first | decide | split <;> decide
    rw [eq,copy.ready.rows_exact.1]
    exact At_frame copy.data fun k low _ => f k (by omega)

private theorem domains_loop (h : Inv a xs s) (ok : Success B.row_domain s u)
    (k : Nat) (left : s.regs R.slot + k + 1 = s.regs R.width) :
    ∃ t, Success B.row_arrow t u ∧ Inv a (xs ++ domains (k+1) (s.regs R.slot)) t ∧
      t.regs R.slot = a.regs R.width ∧ t.regs R.n = s.regs R.n := by
  induction k generalizing s xs
  all_goals
    let ws := [1,5 + s.regs R.slot,3,0]
    let r := setReg (put s ws) R.slot (s.regs R.slot + 1)
    have rInv : Inv a (xs ++ ws) r := (h.append ws).same (by constructor <;> rfl) rfl rfl
    have slot : r.regs R.slot = s.regs R.slot + 1 := rfl
    have widthEq : r.regs R.width = s.regs R.width := rfl
  case zero =>
    have done : ¬r.regs R.slot < r.regs R.width := by omega
    let post := [1,4 + r.regs R.width,3,0,1,5 + r.regs R.width]
    have path : Run B.row_domain s B.row_arrow (put r post) :=
      .store (.store (.store (.store (.assign (.assign (.no (decide_eq_false done)
        (.store (.store (.store (.store (.store (.store (.assign (.label .refl))))))))))))))
    refine ⟨_,ok.after path,?_,left.trans h.width,rfl⟩
    rw [domains,domains,← List.append_assoc]
    have e : s.regs R.slot + 1 = r.regs R.width := by omega
    rw [e]
    exact rInv.append post
  case succ k ih =>
    have more : r.regs R.slot < r.regs R.width := by omega
    have path : Run B.row_domain s B.row_domain r := .store (.store (.store (.store
      (.assign (.assign (.yes (decide_eq_true more) .refl))))))
    obtain ⟨t,rest,inv,eq,n⟩ := ih rInv (ok.after path) (by omega)
    rw [domains,← List.append_assoc]
    exact ⟨t,rest,inv,eq,n⟩

private theorem arrows (h : Inv a xs s) (ok : Success B.row_arrow s u)
    (k : Nat) (slot : s.regs R.slot = k) :
    ∃ t, Success B.bind_row t u ∧ Inv a (xs ++ copies 4 (k+1)) t ∧ t.regs R.n = s.regs R.n := by
  induction k generalizing s xs with
  | zero =>
    have path : Run B.row_arrow s B.bind_row (put s [4,0]) :=
      .store (.store (.assign (.yes (decide_eq_true slot) .refl)))
    exact ⟨_,ok.after path,h.append [4,0],rfl⟩
  | succ k ih =>
    let r := setReg (put s [4,0]) R.slot (s.regs R.slot - 1)
    have nz : s.regs R.slot ≠ 0 := by omega
    have path : Run B.row_arrow s B.row_arrow r :=
      .store (.store (.assign (.no (decide_eq_false nz) (.assign (.jump .refl)))))
    have inv : Inv a (xs ++ [4,0]) r := (h.append _).same (by constructor <;> rfl) rfl rfl
    rw [copies_succ,← List.append_assoc]
    exact ih (s := r) inv (ok.after path) (show s.regs R.slot - 1 = k by omega)

private theorem first_binders (h : Inv a [] a) (ok : Success B.fold_start a u) :
    ∃ t, Success B.row_domain t u ∧ Inv a binders t ∧ t.regs R.slot = 0 ∧
      t.regs R.n = a.regs R.n := by
  obtain ⟨_,next⟩ := h.check ok
  let t := setReg (put a binders) R.slot 0
  let p : Cursor := .scalar (.assign R.slot (.lit 0)) :: .label Label.row_domain.bytes :: B.row_domain
  have table := put_literals p a binders (by decide) (by decide)
  have rest : Success B.row_domain t u := next.after (table.trans (.assign (.label .refl)))
  exact ⟨t,rest,(h.append binders).same (by constructor <;> rfl) rfl rfl,rfl,rfl⟩

theorem open_fold (sel : Selected s a snap i) (ok : Success B.fold_start a u)
    (status : s.mem 524286 ≠ 0) (cap : s.regs R.budget ≤ 524288)
    (pos : s.regs R.out = 1048577 + 2*s.regs R.n) :
    ∃ t, Success B.image_row t u ∧ Inv a (header (width i)) t ∧
      t.regs R.pc = 0 ∧ t.regs R.n = a.regs R.n ∧ Credit t 0 := by
  have widthEq : a.regs R.width = width i := sel.regs.width
  have budget : a.regs R.budget = s.regs R.budget := sel.regs.budget
  have out := sel.out
  have inv : Inv a [] a := Inv.start (by omega) (by omega) (by rw [sel.frame _ (by decide)]; exact status)
  obtain ⟨b,start,h,slot,n⟩ := first_binders inv ok
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (width_pos i))
  change width i = k+1 at hk
  obtain ⟨r,next,rInv,atEnd,nr⟩ := domains_loop h start k (by rw [slot,h.width,widthEq,hk,Nat.zero_add])
  rw [slot,← hk] at rInv
  obtain ⟨v,bind,vInv,nv⟩ := arrows rInv next (width i) (atEnd.trans widthEq)
  let t := setReg (put v [3,0,1,5,3,0]) R.pc 0
  let p : Cursor := .scalar (.assign R.pc (.lit 0)) :: .label Label.image_row.bytes :: B.image_row
  have path : Run B.bind_row v B.image_row t :=
    (put_literals p v [3,0,1,5,3,0] (by decide) (by decide)).trans (.assign (.label .refl))
  have post : Inv a (header (width i)) t :=
    (vInv.append [3,0,1,5,3,0]).same (by constructor <;> rfl) rfl rfl
  have n' : t.regs R.n = a.regs R.n := nv.trans (nr.trans n)
  refine ⟨t,bind.after path,post,rfl,n',?_⟩
  unfold Credit
  rw [post.out,header_length,n',sel.n]
  omega

end FormLang.Stage2.TermParserGuest.Reflection
