import FormLang.Stage2.ImportsGuestLineCopy
import FormLang.Stage2.ImportsGuestLineKeyword

/-! A local row emits a boundary, a separator, or neither, then its exact
stripped bytes. Continuation indentation is read at `line`, not `start`.
Only the initial boundary depends on the DFS stack pointer. -/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

structure Flags (s : St) (h : History) : Prop where
  empty : s.regs R.pending = 0 ↔ h.body = []
  proof : s.regs R.pending = 2 ↔ h.proofOpen = true

def initial (sp out : Nat) : Cells :=
  if sp = 5002 then [0] else if out = 1048576 then [] else [10]

def separator (s : St) (h : History) (row : Cells) : Cells :=
  if h.body = [] then initial (s.regs R.sp) (s.regs R.out)
  else [if joins h row then 32 else 10]

def chunk (s : St) (h : History) (row : Cells) := separator s h row ++ text row

variable {s t : St} {h : History} {row : Cells}

theorem Flags.keep (flags : Flags s h) (st : Stable s t) : Flags t h :=
  ⟨by rw [st.pending]; exact flags.empty, by rw [st.pending]; exact flags.proof⟩

namespace Local

private def emit (s : St) (c : Nat) := setReg (store s (s.regs R.out) c) R.out (s.regs R.out + 1)

private structure Ready (s t : St) (xs : Cells) (k : Nat) : Prop extends Wrote s t xs where
  p : t.regs R.p = s.regs R.p
  start : t.regs R.start = s.regs R.start
  stop : t.regs R.stop = s.regs R.stop
  kind : t.regs R.kind = k

private theorem put (s : St) (c : Nat) : Ready s (emit s c) [c] (s.regs R.kind) :=
  ⟨Wrote.one ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl, rfl,rfl,rfl,rfl⟩

private theorem newline (s : St) : Run B.newline s B.copy (emit s 10) :=
  Run.store (Run.jump (l := .separator) (Run.assign (Run.label Run.refl)))

private theorem first (s : St) :
    ∃ t, Run B.first s B.copy t ∧ Ready s t (initial (s.regs R.sp) (s.regs R.out)) (s.regs R.kind) := by
  unfold initial
  split
  · rename_i root
    exact ⟨emit s 0, Run.yes (l := .boundary) (decide_eq_true root)
      (Run.store (Run.label (Run.assign (Run.label Run.refl)))), put s 0⟩
  rename_i imported
  split
  · rename_i firstOut
    have st : Stable s s := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨s, Run.no (decide_eq_false imported) (Run.yes (l := .copy) (decide_eq_true firstOut)
      Run.refl), ⟨Wrote.empty st, rfl,rfl,rfl,rfl⟩⟩
  · rename_i previous
    exact ⟨emit s 10, Run.no (decide_eq_false imported) (Run.no (decide_eq_false previous)
      (Run.label (newline s))), put s 10⟩

private theorem indent (data : Span s row) (ne : text row ≠ []) :
    indented row = true ↔ s.mem (s.regs R.line) = 32 ∨ s.mem (s.regs R.line) = 9 := by
  cases row with
  | nil => exact (ne rfl).elim
  | cons c cs => rw [(At_cons.mp data.raw).1]; simp [indented]

private theorem joining (data : Span s row) (ne : text row ≠ []) (flags : Flags s h)
    (kind : s.regs R.kind = if declares (key (text row)) then 2 else 1) :
    joins h row = true ↔ s.regs R.pending = 2 ∧ s.regs R.kind ≠ 2 ∧
      (s.mem (s.regs R.line) = 32 ∨ s.mem (s.regs R.line) = 9) := by
  rw [flags.proof, kind, ← indent data ne]
  cases d : declares (key (text row)) <;> simp [joins, d]

private theorem later (data : Span s row) (ne : text row ≠ []) (flags : Flags s h)
    (kind : s.regs R.kind = if declares (key (text row)) then 2 else 1) (nz : s.regs R.pending ≠ 0) :
    Run B.localLine s (if joins h row then B.join else B.newline) s := by
  have iff := joining data ne flags kind
  refine Run.no (decide_eq_false nz) ?_
  by_cases pending : s.regs R.pending = 2
  · refine Run.no (decide_eq_false (not_not_intro pending)) ?_
    by_cases decl : s.regs R.kind = 2
    · rw [ite_eq_right (fun e => (iff.mp e).2.1 decl)]
      exact Run.yes (l := .newline) (decide_eq_true decl) Run.refl
    refine Run.no (decide_eq_false decl) ?_
    by_cases space : s.mem (s.regs R.line) = 32
    · rw [ite_eq_left (iff.mpr ⟨pending, decl, .inl space⟩)]
      exact Run.yes (l := .join) (decide_eq_true space) Run.refl
    refine Run.no (decide_eq_false space) ?_
    by_cases tab : s.mem (s.regs R.line) = 9
    · rw [ite_eq_left (iff.mpr ⟨pending, decl, .inr tab⟩)]
      exact Run.no (decide_eq_false (not_not_intro tab)) (Run.label Run.refl)
    · rw [ite_eq_right (fun e => tab ((iff.mp e).2.2.resolve_left space))]
      exact Run.yes (l := .newline) (decide_eq_true tab) Run.refl
  · rw [ite_eq_right (fun e => pending (iff.mp e).1)]
    exact Run.yes (l := .newline) (decide_eq_true pending) Run.refl

private theorem prepare (data : Span s row) (ne : text row ≠ []) (flags : Flags s h)
    (kind : s.regs R.kind = if declares (key (text row)) then 2 else 1) :
    ∃ t, Run B.localLine s B.copy t ∧ Ready s t (separator s h row)
      (if (h.more row).proofOpen then 2 else 1) := by
  unfold separator
  split
  · rename_i empty
    have zero := flags.empty.mpr empty
    have closed : h.proofOpen = false := by
      cases e : h.proofOpen
      · rfl
      · have := flags.proof.mpr e; omega
    obtain ⟨t, path, w⟩ := first s
    refine ⟨t, Run.yes (l := .first) (decide_eq_true zero) path, ?_⟩
    simpa [History.more, joins, closed, kind] using w
  · rename_i nonempty
    have nz : s.regs R.pending ≠ 0 := fun e => nonempty (flags.empty.mp e)
    have path := later data ne flags kind nz
    cases j : joins h row with
    | false =>
      rw [ite_eq_right (by simp [j])] at path
      refine ⟨emit s 10, path.trans (newline s), ?_⟩
      simpa [History.more, j, kind] using put s 10
    | true =>
      rw [ite_eq_left j] at path
      let a := setReg s R.kind 2
      refine ⟨emit a 32, path.trans (Run.assign (Run.store (Run.jump (l := .separator)
        (Run.assign (Run.label Run.refl))))), ?_⟩
      simp only [History.more, j, Bool.or_true, ite_true]
      exact ⟨Wrote.one ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl, rfl,rfl,rfl,rfl⟩

private theorem render (data : Span s row) (ne : text row ≠ []) (flags : Flags s h)
    (kind : s.regs R.kind = if declares (key (text row)) then 2 else 1)
    (room : s.regs R.out + (chunk s h row).length ≤ 1850000) :
    ∃ t, Run B.localLine s B.next_line t ∧ Wrote s t (chunk s h row) ∧
      t.regs R.p = s.regs R.p ∧ Flags t (h.more row) := by
  obtain ⟨a, path, w⟩ := prepare data ne flags kind
  have safe : a.regs R.out + (text row).length ≤ s.regs R.start := by
    rw [chunk, List.length_append] at room
    rw [w.out, Nat.add_assoc]
    exact Nat.le_trans room (Nat.le_trans (by decide) data.floor)
  have raw : At a.mem (a.regs R.start) (text row) := by
    rw [w.start]; exact w.keep data.text (Nat.le_trans (Nat.le_add_right ..) safe)
  obtain ⟨t, copy, segment, p, pending⟩ := Copy.run raw ne
    (by rw [w.stop, w.start, data.stop]) (by rwa [w.start])
  refine ⟨t, path.trans copy, w.toWrote.append segment, p.trans w.p, ?_⟩
  have eq := pending.trans w.kind
  exact ⟨by rw [eq]; split <;> simp [h.nonempty ne], by rw [eq]; simp⟩

/-- Run the entire local branch and return to the next physical row. -/
theorem run (data : Span s row) (ne : text row ≠ []) (flags : Flags s h)
    (ordinary : key (text row) ≠ ProofSource.ascii "import")
    (room : s.regs R.out + (chunk s h row).length ≤ 1850000) :
    ∃ t, Run B.keyword s B.next_line t ∧ Wrote s t (chunk s h row) ∧
      t.regs R.p = s.regs R.p ∧ Flags t (h.more row) := by
  obtain ⟨a, path, same, p, span, kind⟩ := Keyword.locals data ordinary
  have eq : chunk a h row = chunk s h row := by rw [chunk, chunk, separator, separator, same.sp, same.out]
  obtain ⟨t, tail, w, q, next⟩ := render span ne (flags.keep same) kind (by rwa [same.out, eq])
  rw [eq] at w
  exact ⟨t, path.trans tail, by simpa using (Wrote.empty same).append w, q.trans p, next⟩

end Local
end FormLang.Stage2.ImportsGuest.Line
