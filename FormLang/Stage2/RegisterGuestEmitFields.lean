import FormLang.Stage2.RegisterGuestEmitDecimal

/-! `next_field` has three continuations. The count in the header ends at
`field = p`, the last operand advances to the next row, and every interior
field is loaded from the actual instruction buffer before a space. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa SelfHost SelfHost.Stage1

variable {s : St} {v : Nat}

private theorem advance (last : s.regs R.field + 1 = s.regs R.p + 4) :
    ∃ t, Run B.next_field s B.row t ∧ Wrote s [] t ∧ t.regs R.p = s.regs R.p + 4 := by
  let f := s.regs R.field + 1
  have ne : f ≠ s.regs R.p := by unfold f; omega
  exact ⟨setReg (setReg s R.field f) R.p f,
    Run.assign (Run.no (decide_eq_false ne) (Run.yes (l := .advance) (decide_eq_true last)
      (Run.assign (Run.jump (l := .row) Run.refl)))),.nil rfl rfl rfl rfl,last⟩

private def next (s : St) : St :=
  let f := s.regs R.field + 1
  setReg (setReg (setReg s R.field f) R.val (s.mem f)) R.ch 32

private theorem more (lo : s.regs R.p ≤ s.regs R.field)
    (hi : s.regs R.field + 1 < s.regs R.p + 4) : Run B.next_field s B.separate (next s) := by
  have notHeader : s.regs R.field + 1 ≠ s.regs R.p := by omega
  exact Run.assign (Run.no (decide_eq_false notHeader) (Run.no (decide_eq_false (Nat.ne_of_lt hi))
    (Run.assign (Run.jump (l := .space) (Run.assign (Run.label Run.refl))))))

private theorem fieldLoop (vs : List Nat) (data : At s.mem (s.regs R.field) (v :: vs))
    (val : s.regs R.val = v) (words : ∀ x ∈ v :: vs, x < 2^64)
    (lo : s.regs R.p ≤ s.regs R.field) (len : s.regs R.field + 1 + vs.length = s.regs R.p + 4)
    (powers : Powers s.mem) (low : 5120 ≤ s.regs R.cursor) (away : s.regs R.p + 4 ≤ s.regs R.cursor) :
    Print B.separate s ((s.regs R.ch :: digits v) ++ fields vs) B.row
      (fun t => t.regs R.p = s.regs R.p + 4) := by
  induction vs generalizing s v with
  | nil =>
    rw [fields,List.append_nil]
    apply (separate powers low val (words _ (.head _))).after
    intro t _ pos
    obtain ⟨u,path,frame,p⟩ := advance (s := t) (by rw [pos.field,pos.p]; exact len)
    exact ⟨u,path,frame,by rw [p,pos.p]⟩
  | cons w vs ih =>
    rw [List.length_cons] at len
    apply (separate powers low val (words _ (.head _))).bind
    intro t out pos
    have path := more (s := t) (by rw [pos.p,pos.field]; exact lo)
      (by rw [pos.p,pos.field]; omega)
    apply Print.before path (.nil rfl rfl rfl rfl)
    have tail : At (next t).mem ((next t).regs R.field) (w :: vs) := by
      change At t.mem (t.regs R.field+1) _
      rw [pos.field]
      apply At_frame (At_cons.mp data).2
      intro i _ hi
      rw [List.length_cons] at hi
      exact out.same i (.inl (by omega))
    have value : (next t).regs R.val = w := (At_cons.mp tail).1
    have step := ih tail value (List.forall_mem_cons.mp words).2
      (show t.regs R.p ≤ t.regs R.field+1 by rw [pos.p,pos.field]; omega)
      (show t.regs R.field+1+1+vs.length = t.regs R.p+4 by rw [pos.field,pos.p]; omega)
      (out.powers low powers) (Nat.le_trans low out.lower)
      (show t.regs R.p+4 ≤ t.regs R.cursor by rw [pos.p]; exact Nat.le_trans away out.lower)
    rw [fields]
    exact step.post fun _ h => h.trans (congrArg (·+4) pos.p)

/-- The entire four-field line, beginning with LF and ending at the last
operand digit. There is no trailing space, LF, or NUL. -/
theorem opcode {i : Instr} (data : At s.mem (s.regs R.p) (encode i))
    (words : ∀ x ∈ encode i, x < 2^64) (powers : Powers s.mem)
    (low : 5120 ≤ s.regs R.cursor) (away : s.regs R.p + 4 ≤ s.regs R.cursor) :
    Print B.opcode s (row i) B.row (fun t => t.regs R.p = s.regs R.p + 4) := by
  obtain ⟨op,a,b,c,enc⟩ := encode_eq i
  rw [enc] at data words
  rw [row_eq enc]
  let u := setReg (setReg (setReg s R.field (s.regs R.p)) R.val (s.mem (s.regs R.p))) R.ch 10
  have path : Run B.opcode s B.separate u :=
    Run.assign (Run.assign (Run.assign (Run.jump (l := .separate) Run.refl)))
  exact Print.before path (.nil rfl rfl rfl rfl) (fieldLoop (s := u) [a,b,c] data
    (At_cons.mp data).1 words (Nat.le_refl _) rfl powers low away)

theorem count (powers : Powers s.mem) (low : 5120 ≤ s.regs R.cursor)
    (val : s.regs R.val = v) (word : v < 2^64) (field : s.regs R.field + 1 = s.regs R.p) :
    Print B.space s (32 :: digits v) B.row (fun t => t.regs R.p = s.regs R.p) := by
  let a := setReg s R.ch 32
  have path : Run B.space s B.separate a := Run.assign (Run.label Run.refl)
  apply Print.before path (.nil rfl rfl rfl rfl)
  apply (separate (s := a) powers low val word).after
  intro t _ pos
  have eq : t.regs R.field + 1 = t.regs R.p := by rw [pos.field,pos.p]; exact field
  exact ⟨setReg t R.field (t.regs R.field+1),
    Run.assign (Run.yes (l := .row) (decide_eq_true eq) Run.refl),.nil rfl rfl rfl rfl,pos.p⟩

end FormLang.Stage2.RegisterGuest.Emit
