import FormLang.Stage2.ImportsGuestIndex

/-! The `sys` loop checks the root only. A first non-Sys byte resolves
immediately. An entirely blank root resolves at its NUL. Neither path
writes RAM, while one or more opcodes cause an exact, unstripped copy. -/
namespace FormLang.Stage2.ImportsGuest.SysTest
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open ProofSource (opcode)

/-- Factor out the repeated equality tests without introducing a second
opcode predicate. The instantiated list is definitionally the fixed
`AFILMPRSTW` in `ProofSource.opcode` and the corresponding code suffix. -/
private def probes : List (Fin (2^64)) → Cursor
  | [] =>
    .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.resolve.bytes ::
    .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.resolve.bytes ::
    .label Label.opcode.bytes :: B.opcode
  | c :: cs => .branch ⟨.reg R.ch, .eq, .lit c⟩ Label.opcode.bytes :: probes cs

private theorem classify (s : St) (xs : List (Fin (2^64))) :
    let ch := s.regs R.ch
    Run (probes xs) s (if decide (48 ≤ ch ∧ ch ≤ 57) || (xs.map Fin.val).contains ch
      then B.opcode else B.resolve) s := by
  dsimp only
  induction xs with
  | nil =>
    simp only [List.map_nil,List.contains_nil,Bool.or_false,decide_eq_true_eq]
    by_cases low : s.regs R.ch < 48
    · rw [ite_eq_right (by omega)]; exact Run.yes (l := .resolve) (decide_eq_true low) Run.refl
    refine Run.no (decide_eq_false low) ?_
    by_cases high : s.regs R.ch > 57
    · rw [ite_eq_right (by omega)]; exact Run.yes (l := .resolve) (decide_eq_true high) Run.refl
    rw [ite_eq_left (by omega)]
    exact Run.no (decide_eq_false high) (Run.label Run.refl)
  | cons c cs ih =>
    by_cases hit : s.regs R.ch = c.val
    · rw [ite_eq_left (by simp [hit])]
      exact Run.yes (l := .opcode) (decide_eq_true hit) Run.refl
    refine Run.no (decide_eq_false hit) ?_
    simpa only [Bool.or_eq_true,List.contains_iff_mem,List.map_cons,List.mem_cons,hit,false_or] using ih

private theorem not_opcode {c : Nat} (small : c = 32 ∨ c ≤ 13) : opcode c = false := by
  change (decide (48 ≤ c ∧ c ≤ 57) || ([65,70,73,76,77,80,82,83,84,87] : Cells).contains c) = false
  rw [Bool.or_eq_false_iff,decide_eq_false_iff_not]
  refine ⟨by omega,?_⟩
  have absent : c ∉ ([65,70,73,76,77,80,82,83,84,87] : Cells) := by
    intro found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    omega
  exact Bool.eq_false_iff.mpr (fun found => absent (List.contains_iff_mem.mp found))

private def advance (s : St) (c : Nat) := setReg (setReg s R.ch c) R.p (s.regs R.p + 1)

private theorem test {s : St} {c : Nat} (read : s.mem (s.regs R.p) = c) (nz : c ≠ 0) :
    Run B.sys s (if white c then B.sys else if opcode c then B.opcode else B.resolve) (advance s c) := by
  subst c
  let b := s.mem (s.regs R.p)
  refine Run.assign (Run.no (decide_eq_false nz) (Run.assign ?_))
  by_cases space : b = 32
  · rw [ite_eq_left (show white b = true from decide_eq_true (.inl space))]
    exact Run.yes (l := .sys) (decide_eq_true space) Run.refl
  refine Run.no (decide_eq_false space) ?_
  by_cases low : b < 9
  · have no : white b = false := decide_eq_false (by omega)
    rw [no,not_opcode (c := b) (.inr (by omega)),ite_eq_right (by decide),ite_eq_right (by decide)]
    exact Run.yes (l := .resolve) (decide_eq_true low) Run.refl
  refine Run.no (decide_eq_false low) ?_
  by_cases tab : b ≤ 13
  · rw [ite_eq_left (show white b = true from decide_eq_true (by omega))]
    exact Run.yes (l := .sys) (decide_eq_true tab) Run.refl
  have no : white b = false := decide_eq_false (by omega)
  rw [no,ite_eq_right (by decide)]
  exact Run.no (decide_eq_false tab) (classify (advance s b) [65,70,73,76,77,80,82,83,84,87])

structure Frame (s t : St) : Prop where
  mem : t.mem = s.mem
  start : t.regs R.start = s.regs R.start
  heap : t.regs R.heap = s.regs R.heap
  root : t.regs R.root = s.regs R.root
  out : t.regs R.out = s.regs R.out
  limit : t.regs R.limit = s.regs R.limit

private def accept (k : Nat) (src : Cells) :=
  ((k != 0) || src.any opcode) && src.all (fun c => white c || opcode c)

private def target (b : Bool) := if b then B.sys_end else B.resolve

private theorem scan {src : Cells} {s : St} (bytes : Bytes src) (input : At s.mem (s.regs R.p) (src ++ [0])) :
    ∃ t, Run B.sys s (target (accept (s.regs R.kind) src)) t ∧ Frame s t ∧
      (accept (s.regs R.kind) src = true → t.regs R.kind ≠ 0 ∧ t.regs R.p = s.regs R.p + src.length) := by
  induction src generalizing s with
  | nil =>
    have zero := (At_cons.mp input).1
    have step : Run B.sys s B.sys_end (setReg s R.ch 0) := by
      refine Run.assign (Run.yes (l := .sys_end) (decide_eq_true zero) ?_)
      change Run _ (setReg s R.ch (s.mem (s.regs R.p))) _ _
      rw [zero]; exact Run.refl
    by_cases blank : s.regs R.kind = 0
    · rw [blank,show accept 0 [] = false by rfl]
      exact ⟨_,step.trans (Run.yes (l := .resolve) (decide_eq_true blank) Run.refl),
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp⟩
    · rw [show accept (s.regs R.kind) [] = true by simp [accept,blank]]
      exact ⟨_,step,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ => ⟨blank,rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bytes
    obtain ⟨read,rest⟩ := At_cons.mp input
    have step := test read (by omega)
    cases wh : white c with
    | true =>
      have op := not_opcode ((of_decide_eq_true wh : c = 32 ∨ 9 ≤ c ∧ c ≤ 13).imp_right And.right)
      rw [ite_eq_left wh] at step
      have eq : accept (s.regs R.kind) (c :: cs) = accept (s.regs R.kind) cs := by
        simp [accept,wh,op]
      rw [eq]
      obtain ⟨t,run,frame,last⟩ := ih (s := advance s c) tail rest
      refine ⟨t,step.trans run,⟨frame.mem,frame.start,frame.heap,frame.root,frame.out,frame.limit⟩,?_⟩
      intro ok
      obtain ⟨kind,p⟩ := last ok
      exact ⟨kind,by rw [p,List.length_cons]; change s.regs R.p + 1 + _ = _; omega⟩
    | false =>
      rw [wh,ite_eq_right (by decide)] at step
      cases op : opcode c with
      | false =>
        rw [op,ite_eq_right (by decide)] at step
        rw [show accept (s.regs R.kind) (c :: cs) = false by simp [accept,wh,op]]
        exact ⟨_,step,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp⟩
      | true =>
        rw [ite_eq_left op] at step
        let u := setReg (advance s c) R.kind 1
        have more : Run B.opcode (advance s c) B.sys u := Run.assign (Run.jump (l := .sys) Run.refl)
        have eq : accept (s.regs R.kind) (c :: cs) = accept 1 cs := by simp [accept,op]
        rw [eq]
        obtain ⟨t,run,frame,last⟩ := ih (s := u) tail rest
        refine ⟨t,step.trans (more.trans run),⟨frame.mem,frame.start,frame.heap,frame.root,frame.out,frame.limit⟩,?_⟩
        intro ok
        obtain ⟨kind,p⟩ := last ok
        exact ⟨kind,by rw [p,List.length_cons]; change s.regs R.p + 1 + _ = _; omega⟩

theorem root {s : St} {f : File} {fs : List File} {d : Trie.Dict}
    (a : Indexed f (f :: fs) d s) (ok : Snapshot true (f :: fs)) :
    ∃ t, Run B.sys s (if rawSys f.2 then B.sys_end else B.resolve) t ∧ Frame s t ∧
      (rawSys f.2 = true → t.regs R.kind ≠ 0 ∧ t.regs R.p = s.regs R.p + f.2.length) := by
  have input := (a.db.source (.head _)).text
  rw [←a.cursor] at input
  have path := scan (ok.bytes _ (.head _)).2 input
  have eq : accept (s.regs R.kind) f.2 = rawSys f.2 := by rw [a.kind]; rfl
  rw [eq] at path
  exact path

end FormLang.Stage2.ImportsGuest.SysTest
