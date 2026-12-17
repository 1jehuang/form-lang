import FormLang.Stage2.HostedFileReadEntry
import FormLang.Stage2.HostedFileCleanFrame

/-!
# Slot 20: open for input and verify the returned descriptor

Lines 133 to 150 select the flags using the saved mode. Only a returned
signed descriptor reaches `descriptor_stat`. A nonregular descriptor or
changed identity closes under diagnostic 4. Size mismatch also closes,
but *after* the store of diagnostic 5.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort

def ioStart (o : ReadReplies) : Cursor := if checked o then B.read_bytes else B.read_error

structure Opened (s : St) (o : ReadReplies) (u t : St) (es : List Event) : Prop where
  block : Block B.read u (if o.openRead.rc > 2147483647 then B.halt else ioStart o)
    t es (openActions s o)
  ready : Ready s o t
  fd : t.regs R.fd = o.openRead.rc
  missing : t.mem 50008 = u.mem 50008
  error : t.mem 50007 = if o.openRead.rc ≤ 2147483647 ∧ identified o then 5 else 4

private def args (u : St) : St :=
  let a := store (store (store (store u 50007 4) 9980 257) 9981 (u.regs R.parent)) 9982 268843456
  store a 9983 (if u.regs R.mode = 1 then 526592 else 657664)

private theorem overwrite (u : St) : store (store u 9983 526592) 9983 657664 = store u 9983 657664 := by
  refine NamedScalar.State.ext rfl ?_
  funext i
  by_cases h : i = 9983 <;> simp [store, Isa.upd, h]

private theorem prepare (u : St) : Run B.read u B.open_read (args u) [] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  by_cases mode : u.regs R.mode = 1
  · rw [args, ite_eq_left mode]; exact .yes (decide_eq_true mode) .refl
  rw [args, ite_eq_right mode, ← overwrite]
  exact .no (decide_eq_false mode) (.slot (.label .refl))

private theorem opened (s u : St) (o : ReadReplies) (h : Ready s o u) :
    Block B.read u B.opened (Clean.reply (args u) o.openRead) [sys (args u) o.openRead]
      [.meta (.openRead (decide (s.regs R.mode = 1))) o.openRead] := by
  refine ⟨(prepare u).trans (.sys _ .refl), .single (.meta _ _ _ ?_), ?_⟩
  · change LinuxPort.Call.mk 257 (u.regs R.parent) 268843456
      (if u.regs R.mode = 1 then 526592 else 657664) _ _ _ = _
    simp only [h.cwd, h.mode, LinuxMetadata.call, decide_eq_true_eq]; rfl
  · intro i prot
    have slots := prot.slots
    have off : ∀ j, 9980 ≤ j → j ≤ 9999 → i ≠ j := by omega
    apply Clean.plain_keeps _ _ (by exact of_decide_eq_true rfl) slots
    simp [args, store, Isa.upd, off, prot.diag]

private theorem same {a b : Nat} (eq : a = b) : decide (a ≠ b) = false :=
  decide_eq_false (not_not_intro eq)

/-- The guest tests the two identity words separately and only then
consults the size. No assumption about the descriptor fields is needed. -/
private theorem tests (v : St) :
    let id := (v.mem 54000, v.mem 54001) = (v.regs R.dev, v.regs R.ino)
    Run B.input_fd v (if id ∧ v.mem 54006 = v.regs R.size then B.read_bytes else B.read_error)
      (if id then store v 50007 5 else v) [] := by
  have d : 54000 < 33554432 := by decide
  have n : 54001 < 33554432 := by decide
  have z : 54006 < 33554432 := by decide
  simp only [Prod.mk.injEq]
  by_cases dev : v.mem 54000 = v.regs R.dev
  · refine .no' (same dev) ⟨⟨trivial, d⟩, trivial⟩ ?_
    by_cases ino : v.mem 54001 = v.regs R.ino
    · refine .no' (same ino) ⟨⟨trivial, n⟩, trivial⟩ (.slot ?_)
      simp only [dev, ino, true_and, ite_true]
      split
      · rename_i size; exact .no' (same size) ⟨⟨trivial, z⟩, trivial⟩ .refl
      · rename_i size; exact .yes' (decide_eq_true size) ⟨⟨trivial, z⟩, trivial⟩ .refl
    simp only [ino, and_false, false_and, ite_false]
    exact .yes' (decide_eq_true ino) ⟨⟨trivial, n⟩, trivial⟩ .refl
  simp only [dev, false_and, ite_false]
  exact .yes' (decide_eq_true dev) ⟨⟨trivial, d⟩, trivial⟩ .refl

private def validated (o : ReadReplies) (t : St) : St := if identified o then store t 50007 5 else t

private theorem check (s v : St) (o : ReadReplies) (h : Ready s o v) (state : v.regs R.state = 2) :
    let t := Stat.out .descriptor v o.descriptor
    Run (Stat.target v o.descriptor) t (ioStart o) (validated o t) [] := by
  rw [Stat.target_two _ _ state]
  by_cases reg : o.descriptor.regular = true
  · have run := tests (Stat.out .descriptor v o.descriptor)
    simp only [Stat.dev, Stat.ino, Stat.size, Stat.regs, h.dev, h.ino, h.size] at run
    simp only [ioStart, checked, identified, validated, reg,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact run
  simp only [ioStart, checked, identified, validated,
    Bool.eq_false_iff.mpr reg, Bool.false_and, Bool.false_eq_true, ite_false]
  exact .refl

private theorem descriptor (s v : St) (o : ReadReplies) (h : Ready s o v)
    (fd : v.regs R.fd = o.openRead.rc) (state : v.regs R.state = 2) (diag : v.mem 50007 = 4) :
    ∃ t es, Block B.descriptor_stat v (ioStart o) t es (statActions (.descriptor o.openRead.rc) o.descriptor) ∧
      Ready s o t ∧ t.regs R.fd = o.openRead.rc ∧ t.mem 50008 = v.mem 50008 ∧
      t.mem 50007 = if identified o then 5 else 4 := by
  let w := Stat.out .descriptor v o.descriptor
  have start := Block.stat .descriptor v o.descriptor (Stat.descriptor_records _ _)
  rw [fd] at start
  have path := start.thenSilent (check s v o h state) (by
    intro i prot
    unfold validated; split
    · exact ite_eq_right prot.diag
    · rfl)
  have regs : (validated o w).regs = v.regs := by
    unfold validated; split <;> exact Stat.regs ..
  refine ⟨validated o w, _, path, h.copy (fun i _ _ => congrFun regs i),
    (congrFun regs R.fd).trans fd, ?_, ?_⟩
  · have flag : w.mem 50008 = v.mem 50008 := by
      unfold w; rw [Stat.missing, state, ite_eq_right (by omega)]
    unfold validated; split <;> exact flag
  · unfold validated; split
    · rfl
    · exact (Stat.frame .descriptor v o.descriptor (i := 50007) (by decide) (by decide)
        (by decide) (by decide)).trans diag

/-- Open failure has no `close`. Every descriptor-check failure proceeds
through `read_error` using the fd saved from the actual open reply. -/
theorem openRead (s u : St) (o : ReadReplies) (h : Ready s o u) : ∃ t es, Opened s o u t es := by
  let v := Clean.reply (args u) o.openRead
  let f := setReg v R.fd o.openRead.rc
  have start := opened s u o h
  have kept := Clean.plain_report (args u) o.openRead (by exact of_decide_eq_true rfl)
  have diag : v.mem 50007 = 4 := congrArg Report.error kept
  have flag : v.mem 50008 = u.mem 50008 := congrArg Report.missing kept
  have fits : 9987 < 33554432 := by decide
  by_cases bad : o.openRead.rc > 2147483647
  · have stop : Run B.opened v B.halt f [] :=
      .assign' ⟨trivial, fits⟩ (.yes (decide_eq_true bad) .refl)
    refine ⟨f, [sys (args u) o.openRead], ?_, h.copy ?_, rfl, flag, ?_⟩
    · rw [openActions, ite_eq_left bad, ite_eq_left bad]
      exact start.thenSilent stop (fun _ => rfl)
    · exact fun _ off _ => ite_eq_right off
    · rw [ite_eq_right (fun h => Nat.not_le.mpr bad h.1)]; exact diag
  let a := setReg f R.state 2
  have go : Run B.opened v B.descriptor_stat a [] :=
    .assign' ⟨trivial, fits⟩ (.no (decide_eq_false bad) (.assign (.jump .refl)))
  have ready : Ready s o a := h.copy (fun _ off st => (ite_eq_right st).trans (ite_eq_right off))
  obtain ⟨t, es, rest, data, fd, bit, error⟩ := descriptor s a o ready rfl rfl diag
  refine ⟨t, sys (args u) o.openRead :: es, ?_, data, fd, bit.trans flag, ?_⟩
  · rw [openActions, ite_eq_right bad, ite_eq_right bad]
    exact (start.thenSilent go (fun _ => rfl)).trans rest
  · simp only [Nat.le_of_not_gt bad, true_and]; exact error

end FormLang.Stage2.HostedFile.Read
