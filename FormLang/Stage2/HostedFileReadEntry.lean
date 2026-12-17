import FormLang.Stage2.HostedFileReadSpec

/-!
# Slot 20: first lookup, size limit and exact division

Start at line 84 with the path already packed. `Block` tracks the actual
command snapshots as well as the final RAM frame up to the last close.
`Ready` carries the *loaded* identity, size and division result through
open and descriptor stat, not hypotheses on the second lookup.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort

structure Block (p : Cursor) (s : St) (q : Cursor) (t : St) (es : List Event)
    (ops : List Action) : Prop where
  steps : Run p s q t es
  records : Records es ops
  keeps : ∀ {i}, Protected i → Keeps s t es i

namespace Block
variable {p q r : Cursor} {s t u : St} {es fs : List Event} {ops more : List Action}

theorem trans (a : Block p s q t es ops) (b : Block q t r u fs more) :
    Block p s r u (es ++ fs) (ops ++ more) :=
  ⟨a.steps.trans b.steps, a.records.append b.records, fun h => (a.keeps h).trans (b.keeps h)⟩

theorem silent (steps : Run p s q t []) (mem : ∀ {i}, Protected i → t.mem i = s.mem i) :
    Block p s q t [] [] := ⟨steps, .nil, fun h => .silent (mem h)⟩

theorem thenSilent (a : Block p s q t es ops) (steps : Run q t r u [])
    (mem : ∀ {i}, Protected i → u.mem i = t.mem i) : Block p s r u es ops :=
  ⟨a.steps.thenSilent steps, a.records, fun h =>
    ⟨(mem h).trans (a.keeps h).frame, (a.keeps h).before⟩⟩

theorem stat (k : Stat.Kind) (s : St) (r : Reply) (log : Records (Stat.events k s r) ops) :
    Block (Stat.start k) s (Stat.target s r) (Stat.out k s r) (Stat.events k s r) ops := by
  refine ⟨Stat.run k s r, log, ?_⟩
  intro i h
  have away := h.stat
  have buf : i < 54000 ∨ 54017 < i := by omega
  have md : i ≠ 55000 := by omega
  exact ⟨Stat.frame k s r h.slots buf md h.flag,
    fun _ he => Stat.before_frame k s r he h.slots buf md h.flag⟩

end Block

structure Ready (s : St) (o : ReadReplies) (t : St) : Prop where
  mode : t.regs R.mode = s.regs R.mode
  cwd : t.regs R.parent = LinuxMetadata.atCwd
  data : t.regs R.data = s.regs R.data
  width : t.regs R.width = s.regs R.width
  size : t.regs R.size = o.entry.fields.size
  count : t.regs R.count = Read.count s o
  dev : t.regs R.dev = o.entry.fields.id.1
  ino : t.regs R.ino = o.entry.fields.id.2

theorem Ready.copy {s t u : St} {o : ReadReplies} (h : Ready s o t)
    (eq : ∀ i, i ≠ R.fd → i ≠ R.state → u.regs i = t.regs i) : Ready s o u :=
  ⟨(eq _ (by decide) (by decide)).trans h.mode, (eq _ (by decide) (by decide)).trans h.cwd,
   (eq _ (by decide) (by decide)).trans h.data, (eq _ (by decide) (by decide)).trans h.width,
   (eq _ (by decide) (by decide)).trans h.size, (eq _ (by decide) (by decide)).trans h.count,
   (eq _ (by decide) (by decide)).trans h.dev, (eq _ (by decide) (by decide)).trans h.ino⟩

structure Entry (s : St) (o : ReadReplies) (t : St) (es : List Event) : Prop where
  block : Block B.input s (if accepted s o then B.read else B.halt) t es (entryActions s o)
  missing : t.mem 50008 = if o.entry.rc = Stat.enoent then 1 else 0
  failed : accepted s o = false → t.mem 50007 = error s o
  ready : accepted s o = true → Ready s o t

private def request (s : St) := store (setReg (store s 50007 4) R.state 1) 9982 268843456

private def seen (s : St) (o : ReadReplies) := Stat.out .entry (request s) o.entry

private theorem lookup (s : St) (o : ReadReplies) (cwd : s.regs R.parent = LinuxMetadata.atCwd) :
    Block B.input s (if o.entry.regular then B.input_entry else B.halt) (seen s o)
      (Stat.events .entry (request s) o.entry) (entryActions s o) := by
  have start : Block B.input s B.entry_stat (request s) [] [] := by
    refine .silent (.slot (.assign (.slot (.jump .refl)))) ?_
    intro i h
    have slots := h.slots
    exact (ite_eq_right (show i ≠ 9982 by omega)).trans (ite_eq_right h.diag)
  have lookup := Block.stat .entry (request s) o.entry (Stat.input_records _ _ cwd rfl)
  rw [Stat.target_one _ _ rfl] at lookup
  exact start.trans lookup

private theorem first_missing (s : St) (o : ReadReplies) (zero : s.mem 50008 = 0) :
    (seen s o).mem 50008 = if o.entry.rc = Stat.enoent then 1 else 0 := by
  simp only [seen, Stat.missing, show (request s).regs R.state = 1 from rfl, true_and,
    show (request s).mem 50008 = s.mem 50008 from rfl, zero]

private def marked (t : St) :=
  store (setReg (setReg t R.dev (t.mem 54000)) R.ino (t.mem 54001)) 50007 5

private def selected (t : St) := setReg (marked t) R.size (t.mem 54006)

private def sizeCheck : Cursor :=
  .branch ⟨.load (.lit 54006), .gt, .reg R.size⟩ Label.halt.bytes ::
  .scalar (.assign R.size (.load (.lit 54006))) :: .label Label.measure.bytes :: B.measure

private theorem mark (t : St) : Run B.input_entry t sizeCheck (marked t) [] := by
  refine .assign' ⟨trivial, show 54000 < 33554432 by decide⟩ ?_
  exact .assign' ⟨trivial, show 54001 < 33554432 by decide⟩ (.slot .refl)

private theorem over (t : St) (large : t.mem 54006 > t.regs R.size) :
    Run B.input_entry t B.halt (marked t) [] := by
  refine (mark t).thenSilent ?_
  exact .yes' (decide_eq_true large) ⟨⟨trivial, show 54006 < 33554432 by decide⟩, trivial⟩ .refl

private theorem within (t : St) (small : t.mem 54006 ≤ t.regs R.size) :
    Run B.input_entry t B.measure (selected t) [] := by
  have fits : 54006 < 33554432 := by decide
  refine (mark t).thenSilent ?_
  refine .no' (decide_eq_false (Nat.not_lt.mpr small)) ⟨⟨trivial, fits⟩, trivial⟩ ?_
  exact .assign' ⟨trivial, fits⟩ (.label .refl)

private theorem measured (s : St) (o : ReadReplies) (reading : s.regs R.mode ≤ 2)
    (cwd : s.regs R.parent = LinuxMetadata.atCwd) (cap : s.regs R.size ≤ 8388608)
    (width : HostPacking.Width (s.regs R.width)) (zero : s.mem 50008 = 0)
    (reg : o.entry.regular = true) (small : o.entry.fields.size ≤ s.regs R.size)
    (first : Block B.input s B.input_entry (seen s o) (Stat.events .entry (request s) o.entry)
      (entryActions s o)) : ∃ t es, Entry s o t es := by
  let u := selected (seen s o)
  have saved := Stat.regs .entry (request s) o.entry
  have size : u.regs R.size = o.entry.fields.size := Stat.size ..
  have data : u.regs R.data = s.regs R.data := congrFun saved R.data
  have wid : u.regs R.width = s.regs R.width := congrFun saved R.width
  have md : u.regs R.mode = s.regs R.mode := congrFun saved R.mode
  have window : Measure.span u = span s o := by rw [Measure.span, data, size, wid]; rfl
  have limit : (seen s o).regs R.size = s.regs R.size := congrFun saved R.size
  have fit : (seen s o).mem 54006 ≤ (seen s o).regs R.size := by
    rw [limit, seen, Stat.size]; exact small
  have start := first.thenSilent (within _ fit) (fun h => ite_eq_right h.diag)
  obtain ⟨t, steps, post⟩ := Measure.run u (size ▸ Nat.le_trans small cap) (wid ▸ width)
  have eligibility : accepted s o = (span s o).isSome := by simp [accepted, reg, small]
  rw [Measure.target, window, md, ite_eq_right (Nat.not_lt.mpr reading), ← eligibility] at steps
  refine ⟨t, _, start.thenSilent steps (fun h => post.frame _ h.diag h.stack), ?_, ?_, ?_⟩
  · rw [post.frame _ (by decide) (by decide)]
    exact first_missing s o zero
  · intro fail
    rw [post.error, error, ite_eq_left reg, ite_eq_right (Nat.not_lt.mpr small), ← eligibility,
      fail, ite_eq_right (by decide)]
  · intro ok
    obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp (eligibility ▸ ok : (span s o).isSome = true)
    have count_eq : count s o = a.count := by rw [count, eq]; rfl
    exact ⟨(post.regs _ (.inl (by decide))).trans md,
      (post.regs _ (.inr (by decide))).trans ((congrFun saved R.parent).trans cwd),
      (post.regs _ (.inl (by decide))).trans data, (post.regs _ (.inl (by decide))).trans wid,
      (post.regs _ (.inl (by decide))).trans size,
      (post.accepted a (window.trans eq)).1.trans count_eq.symm,
      (post.regs _ (.inr (by decide))).trans (Stat.dev ..),
      (post.regs _ (.inr (by decide))).trans (Stat.ino ..)⟩

/-- The `ENOENT` flag is derived independently of every later guard. A
regular file that is too large fails with diagnostic 5 before division. -/
theorem entry (s : St) (o : ReadReplies) (reading : s.regs R.mode ≤ 2)
    (cwd : s.regs R.parent = LinuxMetadata.atCwd) (cap : s.regs R.size ≤ 8388608)
    (width : HostPacking.Width (s.regs R.width)) (zero : s.mem 50008 = 0) :
    ∃ t es, Entry s o t es := by
  have first := lookup s o cwd
  by_cases reg : o.entry.regular = true
  · rw [ite_eq_left reg] at first
    by_cases small : o.entry.fields.size ≤ s.regs R.size
    · exact measured s o reading cwd cap width zero reg small first
    have reject : accepted s o = false := by simp [accepted, small]
    have limit : (seen s o).regs R.size = s.regs R.size :=
      congrFun (Stat.regs .entry (request s) o.entry) R.size
    have large : (seen s o).mem 54006 > (seen s o).regs R.size := by
      rw [limit, seen, Stat.size]; exact Nat.lt_of_not_ge small
    refine ⟨marked (seen s o), Stat.events .entry (request s) o.entry, ?_,
      first_missing s o zero, ?_, by simp [reject]⟩
    · rw [reject, ite_eq_right (by decide)]
      exact first.thenSilent (over _ large) (fun h => ite_eq_right h.diag)
    · intro _; rw [error, ite_eq_left reg, ite_eq_left (Nat.lt_of_not_ge small)]; rfl
  · rw [ite_eq_right reg] at first
    have reject : accepted s o = false := by simp [accepted, Bool.eq_false_iff.mpr reg]
    refine ⟨seen s o, Stat.events .entry (request s) o.entry, ?_,
      first_missing s o zero, ?_, by simp [reject]⟩
    · rw [reject, ite_eq_right (by decide)]; exact first
    · intro _; rw [error, ite_eq_right reg, seen]
      exact Stat.frame _ _ _ (by decide) (by decide) (by decide) (by decide)

end FormLang.Stage2.HostedFile.Read
