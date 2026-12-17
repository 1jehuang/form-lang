import FormLang.Stage2.ModuleGuestMemory

/-! Large-mode entry and the two actual NUL scans. The selector, extents
and alphabet decide every edge. No requirement on previous scratch values
or on bytes after the second NUL. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Span
variable {s t : St} {xs imp root : Cells}

def initial (s : St) : St :=
  let t := store (store (store s 524285 0) 524286 5) 524287 0
  let t := store (store t 5006 524288) 5007 655362
  let t := store (store t 5006 8500000) 5007 9286434
  setReg (setReg t R.p 8500000) R.root 0

theorem entry (large : s.mem 524284 = 524288) : Run B.entry s B.span (initial s) := by
  refine .store (.store (.store (.store (.store (.no ?_ (.store (.store
    (.label (.assign (.assign (.label .refl)))))))))))
  exact decide_eq_false (fun h : s.mem 524284 ≠ 524288 => h large)

theorem frame (s : St) (a : Nat) (head : a < 524285 ∨ 524287 < a)
    (ctrl : a < 5006 ∨ 5007 < a) : (initial s).mem a = s.mem a := by
  simp only [initial,store,setReg,Isa.upd]
  repeat rw [ite_eq_right (by omega)]

theorem keep {a : Nat} (data : At s.mem a xs) (big : 8500000 ≤ a) : At (initial s).mem a xs :=
  At_frame data fun i lo _ => frame s _ (by omega) (by omega)

theorem read_char (room : s.regs R.p < s.mem 5007) (ok : allowed (s.mem (s.regs R.p)) = true) :
    Run B.span s B.advance (setReg s R.ch (s.mem (s.regs R.p))) := by
  have ch := of_decide_eq_true ok
  refine .no (decide_eq_false (Nat.not_le.mpr room)) (.assign (.no ?_ (.no ?_ ?_)))
  · exact decide_eq_false (show s.mem (s.regs R.p) ≠ 0 by omega)
  · exact decide_eq_false (show ¬ s.mem (s.regs R.p) > 127 by omega)
  by_cases high : s.mem (s.regs R.p) ≥ 32
  · exact .yes (decide_eq_true high) .refl
  · exact .no (decide_eq_false high) (.no (decide_eq_false
      (show ¬ s.mem (s.regs R.p) < 9 by omega)) (.no (decide_eq_false
      (show ¬ s.mem (s.regs R.p) > 13 by omega)) (.label .refl)))

/-- The cursor stops *before* the first non-span character. -/
theorem scan (data : At s.mem (s.regs R.p) xs) (ok : xs.all allowed = true)
    (room : s.regs R.p + xs.length ≤ s.mem 5007) :
    ∃ t, Run B.span s B.span t ∧ t.mem = s.mem ∧
      t.regs R.p = s.regs R.p + xs.length ∧ t.regs R.root = s.regs R.root := by
  induction xs generalizing s with
  | nil => exact ⟨s,.refl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.length_cons] at room
    let t := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.p (s.regs R.p + 1)
    have a : Run B.span s B.span t := (read_char (s := s) (by omega) (hd.symm ▸ good)).trans
      (.assign (.jump .refl))
    obtain ⟨u,b,mem,p,root⟩ := ih (s := t) tl rest (by
      change s.regs R.p + 1 + xs.length ≤ s.mem 5007; omega)
    refine ⟨u,a.trans b,mem,?_,root⟩
    change u.regs R.p = s.regs R.p + 1 + xs.length at p
    rw [List.length_cons]; omega

private theorem nul (data : At s.mem (s.regs R.p) (xs ++ [0]))
    (ok : xs.all allowed = true) (room : s.regs R.p + xs.length < s.mem 5007) :
    ∃ t, Run B.span s B.boundary t ∧ t.mem = s.mem ∧
      t.regs R.p = s.regs R.p + xs.length ∧ t.regs R.root = s.regs R.root := by
  obtain ⟨prefixData,last⟩ := At_append.mp data
  obtain ⟨t,path,mem,p,root⟩ := scan prefixData ok (Nat.le_of_lt room)
  have bound : ¬ t.regs R.p ≥ t.mem 5007 := by rw [mem,p]; omega
  have zero : t.mem (t.regs R.p) = 0 := by rw [mem,p]; exact (At_cons.mp last).1
  exact ⟨setReg t R.ch (t.mem (t.regs R.p)),path.trans
    (.no (decide_eq_false bound) (.assign (.yes (decide_eq_true zero) .refl))),mem,p,root⟩

theorem first (large : s.mem 524284 = 524288) (data : At s.mem 8500000 (imp ++ [0]))
    (ok : imp.all allowed = true) (room : imp.length < 786434) :
    ∃ t, Run B.entry s B.span t ∧ t.mem = (initial s).mem ∧
      t.regs R.p = rootBase imp ∧ t.regs R.root = rootBase imp := by
  obtain ⟨t,scan,mem,p,r⟩ := nul (s := initial s) (keep (a := 8500000) data (by decide)) ok
    (by change 8500000 + imp.length < 9286434; omega)
  have zero : ¬ t.regs R.root ≠ 0 := fun h => h r
  let u := setReg (setReg t R.root (t.regs R.p + 1)) R.p (t.regs R.p + 1)
  have step : Run B.boundary t B.span u :=
    .no (decide_eq_false zero) (.assign (.jump (.assign (.jump .refl))))
  exact ⟨u,(entry large).trans (scan.trans step),mem,congrArg (· + 1) p,congrArg (· + 1) p⟩

theorem both (input : Input imp root s) (impOK : imp.all allowed = true)
    (rootOK : root.all allowed = true) (room : imp.length + root.length ≤ 786432) :
    ∃ t, Run B.entry s B.begin t ∧ t.mem = (initial s).mem ∧
      t.regs R.p = rootBase imp + root.length ∧ t.regs R.root = rootBase imp := by
  obtain ⟨i,rest⟩ := At_append.mp input.data
  obtain ⟨zero,data⟩ := At_cons.mp rest
  have text : At s.mem 8500000 (imp ++ [0]) :=
    At_append.mpr ⟨i,At_cons.mpr ⟨zero,At_nil _ _⟩⟩
  obtain ⟨t,path,mem,p,r⟩ := first input.large text impOK (by omega)
  have hi : t.regs R.p + root.length < t.mem 5007 := by
    rw [mem,p]; change 8500000 + imp.length + 1 + root.length < 9286434; omega
  have raw : At t.mem (t.regs R.p) (root ++ [0]) := by rw [mem,p]; exact keep data (by unfold rootBase; omega)
  obtain ⟨u,scan,same,q,cursor⟩ := nul raw rootOK hi
  have pos : u.regs R.root ≠ 0 := by rw [cursor,r]; unfold rootBase; omega
  rw [p] at q
  exact ⟨u,path.trans (scan.trans (.yes (decide_eq_true pos) .refl)),same.trans mem,q,cursor.trans r⟩

def initRoot (s : St) : St :=
  let t := setReg (setReg s R.end (s.regs R.p)) R.line (s.regs R.root)
  let t := setReg (setReg t R.mode 0) R.kind 1
  let t := store (store t 5000 0) 5001 0
  setReg (setReg (setReg t R.heap 3700000) R.names 2100000) R.terms 2900000

theorem begin_run (bound : s.regs R.p ≤ s.regs R.root + 131072) :
    Run B.begin s B.row (initRoot s) :=
  .no (decide_eq_false (Nat.not_lt.mpr bound)) (.assign (.assign (.assign (.assign
    (.store (.store (.assign (.assign (.assign (.label .refl))))))))))

structure Ready (imp root : Cells) (s t : St) : Prop extends RootInput imp root t where
  run : Run B.entry s B.row t
  heap : t.regs R.heap = 3700000
  names : t.regs R.names = 2100000
  terms : t.regs R.terms = 2900000
  empty : t.mem 5000 = 0
  count : t.mem 524285 = 0
  status : t.mem 524286 = 5
  length : t.mem 524287 = 0
  frame : ∀ i, (i < 5000 ∨ 5007 < i) → (i < 524285 ∨ 524287 < i) → t.mem i = s.mem i

theorem ready (input : Input imp root s) (span : spanOK true imp root = true) :
    ∃ t, Ready imp root s t := by
  simp only [spanOK,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq] at span
  obtain ⟨⟨⟨total,size⟩,impOK⟩,rootOK⟩ := span
  obtain ⟨t,path,mem,p,r⟩ := both input impOK rootOK total
  have same (a : Nat) (ctrl : a < 5000 ∨ 5007 < a) (head : a < 524285 ∨ 524287 < a) :
      (initRoot t).mem a = s.mem a := by
    change Isa.upd (Isa.upd t.mem 5000 0) 5001 0 a = _
    rw [upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega),mem]
    exact frame _ _ head (by omega)
  have hi : t.regs R.p ≤ t.regs R.root + 131072 := by rw [p,r]; omega
  have data := (At_cons.mp (At_append.mp input.data).2).2
  have large : 8500000 ≤ rootBase imp := by unfold rootBase; omega
  have raw : At (initRoot t).mem (rootBase imp) (root ++ [0]) :=
    At_frame data fun a lo _ => same a (by omega) (by omega)
  have ref (a : Nat) (big : 5001 < a) : (initRoot t).mem a = (initial s).mem a := by
    change Isa.upd (Isa.upd t.mem 5000 0) 5001 0 a = _
    rw [upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega),mem]
  exact ⟨_,⟨raw,ref 5006 (by decide),rfl,rfl,rfl,r,r,p⟩,path.trans (begin_run hi),
    rfl,rfl,rfl,rfl,ref 524285 (by decide),ref 524286 (by decide),ref 524287 (by decide),same⟩

end Span
end FormLang.Stage2.ModuleGuest
