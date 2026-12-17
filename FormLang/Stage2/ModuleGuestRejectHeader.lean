import FormLang.Stage2.ModuleGuestRejectStart

/-! The real `invalid` and `bad_import` exits. A missing declaration name
has status 1, while a program row arriving as an import has status 2 even
if the same characters could be part of a valid root program. -/
namespace FormLang.Stage2.ModuleGuest.Reject
open ProofJobs ProofSource SelfHost SelfHost.Stage1

inductive Reason where
  | invalid | imported | duplicate | use

def Reason.code : Reason → Nat
  | .invalid => 1
  | .imported => 2
  | .duplicate => 3
  | .use => 4

def Reason.atLabel : Reason → Cursor
  | .invalid => B.invalid
  | .imported => B.bad_import
  | .duplicate => B.duplicate
  | .use => B.bad_use

variable {s t u : St} {xs line : Cells} {n : Nat}

theorem reject (why : Reason) (run : Run B.entry s why.atLabel t)
    (count : t.mem 524285 = n) (size : t.mem 524287 = 0)
    (frame : ∀ a, Untouched a → t.mem a = s.mem a) : ∃ u, Diagnostic why.code n s u := by
  have stop : Run why.atLabel t B.halt (store t 524286 why.code) := by
    cases why with
    | use => exact .store (.label (.label .refl))
    | _ => exact .store (.jump .refl)
  refine ⟨_,run.trans stop,rfl,count,size,?_⟩
  intro a away
  have off : a ≠ 524286 := by unfold Untouched at away; omega
  exact (ite_eq_right off).trans (frame a away)

private theorem skip (arg : s.regs R.arg = 0) (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (spaces : xs.all space = true) :
    ∃ t, Run B.name_space s B.invalid t ∧ t.mem = s.mem := by
  induction xs generalizing s with
  | nil =>
    have atEnd : s.regs R.p ≥ s.regs R.stop := Nat.le_of_eq stop.symm
    exact ⟨s,.yes (decide_eq_true atEnd) (.no (decide_eq_false (not_not_intro arg)) (.label .refl)),rfl⟩
  | cons c xs ih =>
    obtain ⟨here,rest⟩ := At_cons.mp data
    obtain ⟨small,tail⟩ := Bool.and_eq_true_iff.mp spaces
    rw [List.length_cons] at stop
    have before : ¬s.regs R.p ≥ s.regs R.stop := by omega
    have blank : ¬s.mem (s.regs R.p) > 32 := by rw [here]; exact Nat.not_lt.mpr (of_decide_eq_true small)
    let v := setReg s R.p (s.regs R.p + 1)
    have go : Run B.name_space s B.name_space v :=
      .no (decide_eq_false before) (.no (decide_eq_false blank) (.assign (.jump .refl)))
    obtain ⟨u,path,mem⟩ := ih (s := v) arg rest
      (by change s.regs R.p + 1 + xs.length = s.regs R.stop; omega) tail
    exact ⟨u,go.trans path,mem⟩

/-- A bare `def` or `theorem` keyword, with any amount of trailing
whitespace in that physical row, does not publish even the empty program. -/
theorem missing_name (input : Input [] line s) (span : spanOK true [] line = true)
    (nl : 10 ∉ line) (decl : declaration line = true)
    (blank : (line.dropWhile (!space ·)).all space = true) : ∃ t, Diagnostic 1 0 s t := by
  have ok := clean (Bool.and_eq_true_iff.mp span).2 nl
  obtain ⟨t,init,addr,data⟩ := locals input span ok decl
  have ne : line ≠ [] := by intro h; rw [h] at decl; contradiction
  obtain ⟨u,row⟩ := Root.row (s := t) ok (.inr rfl) (.inl ne) (by rwa [addr])
  obtain ⟨path,p⟩ := Root.declared row decl
  have mode : u.regs R.mode ≠ 0 := by rw [row.stable.mode,init.phase]; decide
  have head : Header line t u := ⟨row.run.trans (path.trans (.yes (decide_eq_true mode) .refl)),
    row.mem,row.stop,p,row.defKey,row.regs⟩
  obtain ⟨v,b⟩ := HeaderPath.start head
  have split : token line ++ line.dropWhile (!space ·) = line := List.takeWhile_append_dropWhile
  have bytes := (At_append.mp data).1
  rw [←split] at bytes
  have arg : At v.mem (v.regs R.p) (line.dropWhile (!space ·)) := by
    rw [b.mem,b.p,addr]; exact (At_append.mp bytes).2
  have len := congrArg List.length split
  rw [List.length_append] at len
  obtain ⟨w,bad,mem⟩ := skip b.arg arg (by rw [b.p,b.stop]; omega) blank
  have same := mem.trans b.mem
  exact reject .invalid (init.run.trans (b.run.trans bad)) ((congrFun same _).trans init.stage.count)
    ((congrFun same _).trans init.size) (fun i h => (congrFun same _).trans (init.frame _ h))

/-- The imported section cannot inject a program, even with no root rows. -/
theorem imported_program (input : Input line [] s) (span : spanOK true line [] = true)
    (nl : 10 ∉ line) (ne : line ≠ []) (ord : ordinary line = true) : ∃ t, Diagnostic 2 0 s t := by
  have ok := clean (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp span).1).2 nl
  obtain ⟨t,init,addr,data⟩ := imports input span
  obtain ⟨u,row⟩ := Root.row (s := t) ok (.inr rfl) (.inl ne) (by rwa [addr])
  have miss : token line ≠ ascii "def" ∧ token line ≠ ascii "theorem" := by
    simpa [ordinary,declaration] using ord
  have bad : Run B.dispatch u B.bad_import u :=
    .no (decide_eq_false (not_not_intro row.start)) (.no (decide_eq_false (mt row.defKey.mp miss.1))
      (.no (decide_eq_false (mt row.thmKey.mp miss.2))
        (.yes (decide_eq_true (row.stable.mode.trans init.phase)) .refl)))
  exact reject .imported (init.run.trans (row.run.trans bad)) ((congrFun row.mem _).trans init.stage.count)
    ((congrFun row.mem _).trans init.size) (fun i h => (congrFun row.mem _).trans (init.frame _ h))

end FormLang.Stage2.ModuleGuest.Reject
