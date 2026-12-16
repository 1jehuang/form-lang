import FormLang.Stage2.LogicLedgerGuestKeys

/-!
# The three ledger constructors of `logic_source.form`

The empty ledger is `Unit → Unit`. In the nil pass, deleting a single
leading variable can expose the same empty case. In the successor pass,
the whole nonempty key remains live while the fresh head is interned.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb.Ledger
open LogicSource (Bytes)
open Radix Tactics

variable {addr : Names} {s t : St} {f g : Table} {i j : Nat} {w : Bytes} {ws : List Bytes}

/-- The empty path never calls the list-key allocator. -/
private theorem unit (C : Context addr) (ready : Ready addr s f)
    (empty : s.regs R.p < s.regs R.start) (pass : ¬Rejected B.list_start s) :
    ∃ t g, Segment addr B.list_start s f B.suffix t g ∧ Base addr g [] (t.regs R.node) := by
  have pre : Segment addr B.list_start s f B.intern (request s 0 1 0 3) f :=
    .setup ready (.yes (decide_eq_true empty)
      (.assign (.assign (.assign (.assign (.jump .refl)))))) (by constructor <;> rfl)
  obtain ⟨t, g, atom, _, hit⟩ := pre.call C .unit (Nat.zero_le 5) (by change 0 ≠ 3; decide)
    (by change 0 < 1943216; decide) (code := 3) rfl pass
  have next : Segment addr B.unit_done t g B.intern (request t 1 (t.regs R.node) (t.regs R.node) 0) g :=
    .setup atom.ready (.assign (.assign (.assign (.jump (connective_run _))))) (by constructor <;> rfl)
  obtain ⟨u, h, imp, _, row⟩ := next.call C (hit.root next.ready.inv) (by change 1 ≤ 5; decide)
    (by change 1 ≠ 3; decide) (hit.bound next.ready.inv) (code := 0) rfl (noReject pass atom.run)
  exact ⟨u, h, atom.trans imp, .unit (hit.grow imp.grow) row⟩

private theorem skip (skip : s.regs R.mode ≠ 2 ∨ s.mem (s.regs R.start) ≠ s.regs R.variableId) :
    Run B.ledger_done s B.suffix s := by
  by_cases mode : s.regs R.mode = 2
  · exact .no (decide_eq_false (fun ne => ne mode)) (.yes (decide_eq_true
      (skip.resolve_left (fun ne => ne mode))) .refl)
  exact .yes (decide_eq_true mode) .refl

private theorem bound (base : Base addr f (w :: ws) (s.regs R.node)) (inv : Inv addr s f) :
    s.regs R.node < 1943216 := by
  cases base with
  | list _ hit => exact hit.bound inv

private theorem prepend (C : Context addr) (ready : Ready addr s f)
    (mode : s.regs R.mode = 2) (first : s.mem (s.regs R.start) = s.regs R.variableId)
    (head : addr w = s.regs R.variableId) (base : Base addr f (w :: ws) (s.regs R.node))
    (pass : ¬Rejected B.ledger_done s) :
    ∃ t g, Segment addr B.ledger_done s f B.suffix t g ∧
      LedgerValue addr g (s.regs R.mode) (s.regs R.variableId) (w :: ws) (t.regs R.node) := by
  have pre : Segment addr B.ledger_done s f B.intern (request (setReg s R.p (s.regs R.node)) 0 2 0 5) f :=
    .setup ready (.no (decide_eq_false (fun ne => ne mode)) (.no (decide_eq_false (fun ne => ne first))
      (.assign (.assign (.assign (.assign (.assign (.jump .refl)))))))) (by constructor <;> rfl)
  obtain ⟨t, g, atom, pos, hit⟩ := pre.call C .head (Nat.zero_le 5) (by change 0 ≠ 3; decide)
    (by change 0 < 1943216; decide) (code := 5) rfl pass
  change t.regs R.p = s.regs R.node at pos
  have next : Segment addr B.head_done t g B.intern (request t 2 (t.regs R.node) (t.regs R.p) 0) g :=
    .setup atom.ready (.assign (.assign (.assign (.jump (connective_run _))))) (by constructor <;> rfl)
  have small : t.regs R.p < 1943216 := pos.symm ▸ bound base ready.inv
  obtain ⟨u, h, conj, _, row⟩ := next.call C (hit.root next.ready.inv) (by change 2 ≤ 5; decide)
    (by change 2 ≠ 3; decide) small (code := 0) rfl (noReject pass atom.run)
  change Hit h 2 (t.regs R.node) (t.regs R.p) (u.regs R.node) at row
  rw [pos] at row
  have all := atom.trans conj
  exact ⟨u, h, all, .prepend mode head (hit.grow conj.grow) (base.grow all.grow) row⟩

private theorem first_read (span : Span addr s.mem (s.regs R.start) j (w :: ws))
    (atom : Segment addr B.list_start s f B.ledger_done t g) : t.mem (t.regs R.start) = addr w := by
  rw [atom.start, atom.tokens _ span.head.lo span.head.hi, span.head.read]

private theorem plain (span : Span addr s.mem (s.regs R.start) j (w :: ws))
    (C : Context addr) (ready : Ready addr s f) (pos : s.regs R.p = j - 1)
    (ordinary : s.regs R.mode ≠ 2 ∨ addr w ≠ s.regs R.variableId) (pass : ¬Rejected B.list_start s) :
    ∃ t g, Segment addr B.list_start s f B.suffix t g ∧ Base addr g (w :: ws) (t.regs R.node) := by
  obtain ⟨t, g, atom, base⟩ := span.atom C ready pos pass
  have last := skip (s := t) (by rw [atom.mode, atom.variableId, first_read span atom]; exact ordinary)
  exact ⟨t, g, {atom with run := atom.run.trans last}, base⟩

private theorem kept (span : Span addr s.mem (s.regs R.start) j (w :: ws))
    (C : Context addr) (ready : Ready addr s f) (pos : s.regs R.p = j - 1)
    (keep : s.regs R.mode ≠ 1 ∨ addr w ≠ s.regs R.variableId) (pass : ¬Rejected B.list_start s) :
    ∃ t g, Segment addr B.list_start s f B.suffix t g ∧
      LedgerValue addr g (s.regs R.mode) (s.regs R.variableId) (w :: ws) (t.regs R.node) := by
  by_cases add : s.regs R.mode = 2 ∧ addr w = s.regs R.variableId
  · obtain ⟨t, g, atom, base⟩ := span.atom C ready pos pass
    have first := (first_read span atom).trans (add.2.trans atom.variableId.symm)
    obtain ⟨u, h, conj, value⟩ := prepend C atom.ready (atom.mode.trans add.1) first
      (add.2.trans atom.variableId.symm) base (noReject pass atom.run)
    rw [atom.mode, atom.variableId] at value
    exact ⟨u, h, atom.trans conj, value⟩
  have ordinary : s.regs R.mode ≠ 2 ∨ addr w ≠ s.regs R.variableId := by omega
  obtain ⟨t, g, run, base⟩ := plain span C ready pos ordinary pass
  exact ⟨t, g, run, .keep keep ordinary base⟩

private theorem dropped (span : Span addr s.mem i j (w :: ws))
    (C : Context addr) (ready : Ready addr s f) (pos : s.regs R.p = j - 1)
    (start : s.regs R.start = i + 2) (mode : s.regs R.mode = 1) (pass : ¬Rejected B.list_start s) :
    ∃ t g, Segment addr B.list_start s f B.suffix t g ∧ Base addr g ws (t.regs R.node) := by
  cases span with
  | last => exact unit C ready (by omega) pass
  | more _ rest =>
    rw [← start] at rest
    cases ws with
    | nil => cases rest
    | cons => exact plain rest C ready pos (.inl (by omega)) pass

/-- In mode 1 an initial occurrence of X is skipped by advancing `start`,
not by altering the tape or the terminal pointer `p`. -/
def pivot (s : St) :=
  if s.regs R.mode = 1 ∧ s.mem (s.regs R.start) = s.regs R.variableId then s.regs R.start + 2
  else s.regs R.start

abbrev advance (s : St) := shift (setReg s R.p (s.regs R.tok - 1))
abbrev staged (s : St) := setReg (advance s) R.start (pivot s)

private theorem unchanged (skip : ¬(s.regs R.mode = 1 ∧ s.mem (s.regs R.start) = s.regs R.variableId)) :
    staged s = advance s := by
  unfold staged pivot
  rw [ite_eq_right skip]
  apply NamedScalar.State.ext
  · funext r
    by_cases eq : r = R.start
    · subst r; rfl
    · exact ite_eq_right eq
  · rfl

theorem prepare (closed : word s = 93) : Run B.list_end s B.list_start (staged s) := by
  refine .no (decide_eq_false (fun ne => ne closed)) (.assign (.assign ?_))
  by_cases one : s.regs R.mode = 1
  · refine .no (decide_eq_false (fun ne => ne one)) ?_
    by_cases same : s.mem (s.regs R.start) = s.regs R.variableId
    · unfold staged pivot
      rw [ite_eq_left ⟨one, same⟩]
      exact .no (decide_eq_false (fun ne => ne same)) (.assign (.label .refl))
    · rw [unchanged (fun h => same h.2)]
      exact .yes (decide_eq_true same) .refl
  · rw [unchanged (fun h => one h.1)]
    exact .yes (decide_eq_true one) .refl

/-- The selected range is allowed to be empty before or after the drop.
No cross-pass presence assumption on the key is needed. -/
theorem build (C : Context addr) (ready : Ready addr s f) (lo : 2600000 ≤ s.regs R.start)
    (range : (ws = [] ∧ s.regs R.tok = s.regs R.start) ∨
      Span addr s.mem (s.regs R.start) (s.regs R.tok) ws)
    (pass : ¬Rejected B.list_start (staged s)) :
    ∃ t g, Segment addr B.list_start (staged s) f B.suffix t g ∧
      LedgerValue addr g (s.regs R.mode) (s.regs R.variableId) ws (t.regs R.node) := by
  have init : Ready addr (staged s) f := ready.frame rfl rfl rfl rfl (fun _ _ => rfl)
  rcases range with ⟨rfl, eq⟩ | span
  · have empty : (staged s).regs R.p < (staged s).regs R.start := by
      change s.regs R.tok - 1 < pivot s
      unfold pivot; split <;> omega
    obtain ⟨t, g, run, base⟩ := unit C init empty pass
    exact ⟨t, g, run, .empty base⟩
  cases ws with
  | nil => generalize s.regs R.tok = j at span; cases span
  | cons w ws =>
    by_cases drop : s.regs R.mode = 1 ∧ addr w = s.regs R.variableId
    · have start : (staged s).regs R.start = s.regs R.start + 2 := by
        change pivot s = _
        rw [pivot, span.head.read, ite_eq_left drop]
      obtain ⟨t, g, run, base⟩ := dropped (s := staged s) span C init rfl start drop.1 pass
      exact ⟨t, g, run, .drop drop.1 drop.2 base⟩
    · have start : (staged s).regs R.start = s.regs R.start := by
        change pivot s = _
        rw [pivot, span.head.read, ite_eq_right drop]
      have rest : Span addr (staged s).mem ((staged s).regs R.start) (s.regs R.tok) (w :: ws) := by
        rw [start]; exact span
      have keep : s.regs R.mode ≠ 1 ∨ addr w ≠ s.regs R.variableId := by omega
      exact kept rest C init rfl keep pass

end FormLang.Stage2.LogicParserGuest.Climb.Ledger
