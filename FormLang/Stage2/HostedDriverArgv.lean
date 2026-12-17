import FormLang.Stage2.HostedDriverArgvSpec

/-! Checked execution of `bootstrap/driver.form` from `options` through
line 187. No table construction, service reply or post-`normal` step. -/
namespace FormLang.Stage2.HostedDriver

private def initialized (s : St) : St :=
  let a := setReg (setReg s R.argc (s.mem 0)) R.pos 2
  let a := setReg (setReg (setReg a R.src 0) R.out 0) R.ref 0
  let a := setReg (setReg (setReg a R.kind 0) R.mode 0) R.req 0
  serve (setReg a R.last 0) (argvMem s.mem (s.regs R.p - 300000))

private theorem options (s : St) : Run B.options s B.next (initialized s) [] := by
  refine Run.slot (safe := ⟨trivial, trivial⟩) ?_
  refine Run.assign ⟨trivial, show 0 < 33554432 by decide⟩ ?_
  iterate 8 refine Run.assign trivial ?_
  iterate 5 refine Run.slot ?_
  exact Run.label Run.refl

private def advance (s : St) : St :=
  setReg (setReg s R.arg (s.mem (s.regs R.pos))) R.pos (s.regs R.pos + 1)

private theorem fetch (s : St) (argc : s.regs R.argc = 3) (pos : s.regs R.pos ≤ 3) :
    Run B.next s (B.next.drop 3) (advance s) [] := by
  have more : ¬ s.regs R.pos > s.regs R.argc := by omega
  have read : s.regs R.pos < 33554432 := by omega
  have inc : s.regs R.pos + 1 < 2^64 := by omega
  exact Run.no (decide_eq_false more) trivial trivial
    (Run.assign ⟨trivial, read⟩ (Run.assign ⟨trivial, trivial, inc⟩ Run.refl))

/-- Both positions take the nondash branch, without using `--` or
entering the option-name table. -/
private theorem positional (s : St) (argc : s.regs R.argc = 3) (pos : s.regs R.pos ≤ 3)
    (req : s.regs R.req = 0) (last : s.regs R.last = 0)
    (arg : Operand s.mem (s.mem (s.regs R.pos))) : Run B.next s B.operand (advance s) [] := by
  have safe := Nat.lt_trans arg.hi (by decide : 200000 < 33554432)
  refine (fetch s argc pos).thenSilent ?_
  refine Run.no (decide_eq_false arg.nonempty) ⟨trivial, safe⟩ trivial ?_
  refine Run.no (decide_eq_false (show ¬ s.regs R.req ≥ 131 by rw [req]; decide)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.req ≠ 2 by rw [req]; decide)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.req ≠ 1 by rw [req]; decide)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.last ≠ 1 by rw [last]; decide)) trivial trivial ?_
  exact Run.yes (l := .operand) (decide_eq_true arg.nondash) ⟨trivial, safe⟩ trivial Run.refl

private def withSource (s : St) : St := setReg (advance (initialized s)) R.src (s.mem 2)
private def parsed (s : St) : St := setReg (advance (withSource s)) R.out (s.mem 3)

private theorem first (s : St) (argc : s.mem 0 = 3) (src : Operand s.mem (s.mem 2)) :
    Run B.options s B.next (withSource s) [] := by
  refine (options s).thenSilent ?_
  refine (positional (initialized s) argc (Nat.le_succ 2) rfl rfl
    (src.argvMem (s.regs R.p - 300000))).thenSilent ?_
  exact Run.no rfl trivial trivial (Run.assign trivial (Run.jump (l := .next) Run.refl))

private theorem scan (s : St) (argc : s.mem 0 = 3) (src : Operand s.mem (s.mem 2))
    (out : Operand s.mem (s.mem 3)) : Run B.options s B.ready (parsed s) [] := by
  refine (first s argc src).thenSilent ?_
  refine (positional (withSource s) argc (Nat.le_refl 3) rfl rfl
    (out.argvMem (s.regs R.p - 300000))).thenSilent ?_
  refine Run.yes (l := .target) (decide_eq_true src.ne_zero) trivial trivial ?_
  refine Run.no rfl trivial trivial (Run.assign trivial (Run.jump (l := .next) ?_))
  have done : 4 > s.mem 0 := by rw [argc]; decide
  exact Run.yes (l := .ready) (decide_eq_true done) trivial trivial Run.refl

/-- In test order. These are words of the original memory, not assumptions
about any later comparison result. -/
private abbrev clear (m : Mem) :=
  m 131 = 0 ∧ m 135 = 0 ∧ m 134 = 0 ∧ m 132 = 0 ∧ m 133 = 0

private theorem clear_iff {m : Mem} : clear m ↔ ∀ i, 131 ≤ i → i ≤ 135 → m i = 0 := by
  constructor
  · rintro ⟨a, b, c, d, e⟩ i lo hi
    have : i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h 131 (by decide) (by decide), h 135 (by decide) (by decide),
      h 134 (by decide) (by decide), h 132 (by decide) (by decide), h 133 (by decide) (by decide)⟩

/-- Short circuit a `!= 0 goto usage` test, checking only the load on
this edge. The tail is required only if the current word is zero. -/
private theorem releaseGuard {p : Code} {s : St} {k : Fin (2^64)} {ok : Prop} [Decidable ok]
    (needs : ok → s.mem k.val = 0)
    (tail : s.mem k.val = 0 → Run p s (if ok then B.normal else B.usage) s [])
    (safe : k.val < 33554432 := by exact of_decide_eq_true rfl) :
    Run (.branch ⟨.load (.lit k), .ne, .lit 0⟩ Label.usage.bytes :: p) s
      (if ok then B.normal else B.usage) s [] := by
  by_cases zero : s.mem k.val = 0
  · exact Run.no (decide_eq_false (fun ne => ne zero)) ⟨trivial, safe⟩ trivial (tail zero)
  rw [ite_eq_right (fun h => zero (needs h))]
  exact Run.yes (l := .usage) (decide_eq_true zero) ⟨trivial, safe⟩ trivial Run.refl

private theorem guards (s : St) (src : s.mem 2 ≠ 0) :
    Run B.ready (parsed s) (if clear s.mem then B.normal else B.usage) (parsed s) [] := by
  refine Run.no rfl trivial trivial ?_
  have read : 131 < 33554432 := by decide
  by_cases a : s.mem 131 = 0
  case neg =>
    rw [ite_eq_right (show ¬ clear s.mem from fun h => a h.1)]
    exact Run.no (decide_eq_false a) ⟨trivial, read⟩ trivial
      (Run.yes (l := .usage) rfl trivial trivial Run.refl)
  refine Run.yes (l := .commands) (decide_eq_true a) ⟨trivial, read⟩ trivial ?_
  iterate 2 refine Run.no rfl trivial trivial ?_
  refine Run.label ?_
  iterate 3 refine Run.no rfl trivial trivial ?_
  refine Run.no (decide_eq_false src) trivial trivial (Run.no rfl trivial trivial ?_)
  refine releaseGuard (fun h => h.2.1) (fun b => ?_)
  iterate 2 refine Run.no rfl trivial trivial ?_
  refine releaseGuard (fun h => h.2.2.1) (fun c => ?_)
  refine Run.no rfl trivial trivial ?_
  refine releaseGuard (fun h => h.2.2.2.1) (fun d => ?_)
  refine releaseGuard (fun h => h.2.2.2.2) (fun e => ?_)
  rw [ite_eq_left (show clear s.mem from ⟨a, b, c, d, e⟩)]
  exact Run.yes (l := .normal) rfl trivial trivial Run.refl

/-- Two ordinary positional arguments reach the implicit ELF handoff,
with the exact host resource length and no service events. -/
theorem argv_run {s : St} (h : Argv s) : ∃ t, Run B.options s B.normal t [] ∧ ArgvResult s t := by
  have go := guards s h.src.ne_zero
  rw [ite_eq_left (clear_iff.mpr h.controls)] at go
  refine ⟨parsed s, (scan s h.argc h.src h.out).thenSilent go,
    ⟨h.out.ne_zero, .inl rfl, rfl⟩, rfl, rfl, rfl, rfl, h.status, ?_⟩
  change argvMem s.mem (s.regs R.p - 300000) = _
  rw [h.endPos, Nat.add_sub_cancel_left]

private theorem stores_of_eq {a m : Mem} {n : Nat} (h : a = argvMem m n) :
    a 8814 = n ∧ a 3000 = 10 ∧ a 3001 = 32 ∧ a 3002 = 45 ∧ a 3003 = 62 ∧ a 3004 = 32 := by
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pin each overwritten word separately from the frame. -/
theorem ArgvResult.stores {s t : St} (h : ArgvResult s t) :
    t.mem 8814 = (LinuxSeed.resourceWords LinuxSeed.hostText).length ∧
    t.mem 3000 = 10 ∧ t.mem 3001 = 32 ∧ t.mem 3002 = 45 ∧ t.mem 3003 = 62 ∧ t.mem 3004 = 32 :=
  stores_of_eq h.mem

/-- Any dirty release word, including 131 with its separate mode check,
diverts the two positional arguments to `usage` before any port event. -/
theorem argv_dirty {s : St} (argc : s.mem 0 = 3) (src : Operand s.mem (s.mem 2))
    (out : Operand s.mem (s.mem 3)) {i : Nat} (lo : 131 ≤ i) (hi : i ≤ 135) (dirty : s.mem i ≠ 0) :
    ∃ t, Run B.options s B.usage t [] ∧ t.mem i = s.mem i ∧
      t.mem = argvMem s.mem (s.regs R.p - 300000) := by
  have go := guards s src.ne_zero
  have bad : ¬ clear s.mem := fun ok => dirty (clear_iff.mp ok i lo hi)
  rw [ite_eq_right bad] at go
  exact ⟨parsed s, (scan s argc src out).thenSilent go,
    argvMem_frame s.mem (s.regs R.p - 300000) i (by omega) (.inl (by omega)), rfl⟩

/-- An empty output argument is rejected at the byte test, not assigned
as a target. There are no hypotheses on the release words in this case. -/
theorem argv_empty_out {s : St} (argc : s.mem 0 = 3) (src : Operand s.mem (s.mem 2))
    (lo : 100000 ≤ s.mem 3) (hi : s.mem 3 < 200000) (empty : s.mem (s.mem 3) = 0) :
    ∃ t, Run B.options s B.usage t [] ∧ t.regs R.src = s.mem 2 ∧ t.regs R.out = 0 ∧
      t.mem = argvMem s.mem (s.regs R.p - 300000) := by
  have zero := (argvMem_frame s.mem (s.regs R.p - 300000) (s.mem 3)
    (by omega) (.inr (by omega))).trans empty
  have read := Nat.lt_trans hi (by decide : 200000 < 33554432)
  refine ⟨advance (withSource s), ?_, rfl, rfl, rfl⟩
  refine (first s argc src).thenSilent ((fetch (withSource s) argc (Nat.le_refl 3)).thenSilent ?_)
  exact Run.yes (l := .usage) (decide_eq_true zero) ⟨trivial, read⟩ trivial Run.refl

end FormLang.Stage2.HostedDriver
