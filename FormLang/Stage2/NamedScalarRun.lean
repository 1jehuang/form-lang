import FormLang.Stage2.NamedScalarCore

/-! A frame argument for the scalar expression stack. No hypothesis says
that a source and destination differ, that scratch starts at zero, or that
computed addresses are distinct. The exact source cost counts the implicit
copy pair as well as all expression operations. -/
namespace FormLang.Stage2.NamedScalar
open Isa

variable {n : Nat} {b : Bool}

/-- Fold the real basic instruction semantics in record order. -/
def run (bs : List Basic) (s : MSt) : MSt := bs.foldl (fun t i => execB i t) s

private theorem run_append (xs ys : List Basic) (s : MSt) :
    run (xs ++ ys) s = run ys (run xs s) := List.foldl_append

private theorem run_one (i : Basic) (s : MSt) : run [i] s = execB i s := rfl

private theorem exec_op (op : Op) (d a b : Nat) (s : MSt) :
    execB (op.instr d a b) s =
      {s with regs := upd s.regs d (op.eval (s.regs a) (s.regs b))} := by
  cases op <;> rfl

/-- The only possible writes are in the allocated interval and at the
redirected destination. A bare name makes no write, even at `dest`. -/
structure Expr.Reduced (e : Expr n b) (base dest : Nat) (s : MSt) (src : Nat) (t : MSt) : Prop where
  value : t.regs src = e.eval (view n s)
  memory : t.mem = s.mem
  frame : ∀ i, i < base ∨ base + e.need ≤ i → i ≠ dest ∨ e.held = 0 → t.regs i = s.regs i

private theorem Expr.Reduced.spare {e : Expr n b} {base i s t}
    (ok : e.Reduced base base s i t) (r : Nat) (away : r < base ∨ base + e.need ≤ r) :
    t.regs r = s.regs r :=
  ok.frame r away (by have := e.held_le; omega)

private theorem Expr.Reduced.named {e : Expr n b} {base i s t}
    (ok : e.Reduced base base s i t) (start : n ≤ base) : view n t = view n s := by
  refine State.ext ?_ ok.memory
  funext r
  exact ok.spare r.val (.inl (Nat.lt_of_lt_of_le r.isLt start))

/-- The left result survives the evaluation of the right operand. This is
also the liveness rule for the store address across an entire RHS. -/
private theorem pair {x : Expr n true} {y : Expr n b} {base next i j : Nat} {s t u : MSt}
    (start : n ≤ base) (left : x.Reduced base base s i t)
    (advance : next = base + x.held) (live : i < next) (right : y.Reduced next next t j u) :
    u.regs i = x.eval (view n s) ∧ u.regs j = y.eval (view n s) ∧ u.mem = s.mem ∧
    ∀ k, k < base ∨ base + max x.need (x.held + y.need) ≤ k → u.regs k = s.regs k := by
  refine ⟨(right.spare i (.inl live)).trans left.value, ?_, right.memory.trans left.memory, ?_⟩
  · rw [right.value, left.named start]
  · intro k away
    exact (right.spare k (by omega)).trans (left.spare k (by omega))

/-- General redirectable expression lemma. `dest` can alias any input or
temporary since the redirected write is the last one. Only `base` needs
to be above the names. Admission separately proves physical slot bounds. -/
theorem Expr.correct (e : Expr n b) (base dest sp : Nat) (s : MSt) (start : n ≤ base) :
    e.Reduced base dest s (e.expand base dest sp).src (run (e.expand base dest sp).code s) := by
  induction e generalizing base dest sp s with
  | reg r => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | lit k =>
    refine ⟨by simp [expand, run_one, execB, upd, eval], rfl, ?_⟩
    intro i _ guard
    have ne := guard.resolve_right Nat.one_ne_zero
    simp [expand, run_one, execB, upd, ne]
  | load a ih =>
    have h := ih base base (sp+1) s start
    simp only [expand, run_append, run_one, execB]
    refine ⟨?_, h.memory, ?_⟩
    · simp [upd, h.memory, h.value, eval, view]
    · intro i away guard
      simp only [upd, ite_eq_right (guard.resolve_right Nat.one_ne_zero)]
      simp only [need] at away
      exact h.spare i (by omega)
  | bin x op y ihx ihy =>
    let l := x.expand base base sp
    have left := ihx base base sp s start
    have next : l.next = base + x.held := x.next_eq _ _ _
    have right := ihy l.next l.next sp (run l.code s) (by omega)
    obtain ⟨vx, vy, mem, frame⟩ := pair start left next (x.src_lt _ _ start) right
    simp only [expand, run_append, run_one, exec_op]
    refine ⟨?_, mem, ?_⟩
    · simp only [upd, ↓reduceIte, eval, ← vx, ← vy]; rfl
    · intro i away guard
      simp only [upd, ite_eq_right (guard.resolve_right Nat.one_ne_zero)]
      simp only [need] at away
      exact frame i (by omega)

/-- The first unnamed register is observably cleared, even for `d = d`. -/
theorem copy_run (d r : Fin n) (s : MSt) :
    run (Line.assign d (.reg r)).expand.code s =
      {s with regs := upd (upd s.regs n 0) d.val (s.regs r.val)} := by
  rw [Line.copy]
  simp [run, execB, upd, Nat.ne_of_lt r.isLt]

def Line.target : Line n → Option Nat
  | .assign d _ => some d.val
  | .store .. => none

/-- Non-target names and every register beyond this line's peak are spared. -/
def Line.Spares (l : Line n) (r : Nat) : Prop :=
  l.target ≠ some r ∧ (r < n ∨ n + l.need ≤ r)

private theorem assign {d : Fin n} {e : Expr n true} {s t : MSt}
    (value : t.regs d.val = e.eval (view n s)) (memory : t.mem = s.mem)
    (frame : ∀ i, (Line.assign d e).Spares i → t.regs i = s.regs i) :
    view n t = (Line.assign d e).eval (view n s) := by
  refine State.ext ?_ memory
  funext r
  change t.regs r.val = if r = d then e.eval (view n s) else s.regs r.val
  split
  · subst r; exact value
  · rename_i diff
    exact frame r.val ⟨fun eq => diff (Fin.ext (Option.some.inj eq).symm), .inl r.isLt⟩

theorem Line.correct (l : Line n) (s : MSt) :
    let t := run l.expand.code s
    view n t = l.eval (view n s) ∧ ∀ r, l.Spares r → t.regs r = s.regs r := by
  cases l with
  | assign d e =>
    dsimp only
    by_cases bare : e.held = 0
    · obtain ⟨a, rfl⟩ := e.bare bare
      rw [copy_run]
      have frame (r : Nat) (spare : (Line.assign d (.reg a)).Spares r) :
          upd (upd s.regs n 0) d.val (s.regs a.val) r = s.regs r := by
        simp only [Spares, target, ne_eq, Option.some.injEq, need, Expr.need] at spare
        rw [upd, ite_eq_right (by omega), upd, ite_eq_right (by omega)]
      exact ⟨NamedScalar.assign (by simp [upd, Expr.eval, view]) rfl frame, frame⟩
    · rw [assign_computed d e bare]
      have h := e.correct n d.val 0 s (Nat.le_refl _)
      have value := h.value
      rw [e.src_dest bare] at value
      have frame (r : Nat) (spare : (Line.assign d e).Spares r) :
          (run (e.expand n d.val 0).code s).regs r = s.regs r := by
        simp only [Spares, target, ne_eq, Option.some.injEq, need] at spare
        exact h.frame r (by omega) (.inl (Ne.symm spare.1))
      exact ⟨NamedScalar.assign value h.memory frame, frame⟩
  | store a e =>
    let x := a.expand n n 0
    have next : x.next = n + a.held := a.next_eq _ _ _
    have addr := a.correct n n 0 s (Nat.le_refl _)
    have rhs := e.correct x.next x.next 0 (run x.code s) (by omega)
    obtain ⟨va, ve, mem, frame⟩ := pair (Nat.le_refl n) addr next (a.src_lt _ _ (Nat.le_refl _)) rhs
    simp only [expand, run_append, run_one, execB]
    refine ⟨State.ext ?_ ?_, fun r spare => frame r spare.2⟩
    · funext r; exact frame r.val (.inl r.isLt)
    · change upd _ _ _ = upd s.mem (a.eval (view n s)) (e.eval (view n s))
      rw [← va, ← ve, ← mem]

/-! ## Exact whole-program runs -/

/-- Count retired rows, loads and stores from syntax, not by running the
compiler. A literal and either arithmetic operator each cost one row. -/
def Expr.cost {b : Bool} : Expr n b → Cost Res
  | .reg _ => 0
  | .lit _ => mk 1 0 0 0
  | .load a => a.cost + mk 1 1 0 0
  | .bin x _ y => x.cost + y.cost + mk 1 0 0 0

def Line.cost : Line n → Cost Res
  | .assign _ e => if e.held = 0 then mk 2 0 0 0 else e.cost
  | .store a e => a.cost + e.cost + mk 1 0 1 0

def cost (p : List (Line n)) : Cost Res := p.foldr (fun l c => l.cost + c) 0

private def charge (bs : List Basic) : Cost Res := bs.foldr (fun i c => bcost i + c) 0

private theorem charge_append (xs ys : List Basic) :
    charge (xs ++ ys) = charge xs + charge ys := by
  induction xs with
  | nil => exact (Cost.zero_add _).symm
  | cons i xs ih => exact (congrArg (bcost i + ·) ih).trans (Cost.add_assoc ..).symm

private theorem charge_one (i : Basic) : charge [i] = bcost i := Cost.add_zero _

private theorem Expr.charge_eq (e : Expr n b) (base dest sp : Nat) :
    charge (e.expand base dest sp).code = e.cost := by
  induction e generalizing base dest sp with
  | reg => rfl
  | lit => exact charge_one _
  | load a ih => simp only [expand, cost, charge_append, charge_one, ih, bcost]
  | bin x op y ihx ihy =>
    simp only [expand, cost, charge_append, charge_one, ihx, ihy]
    cases op <;> rfl

private theorem Line.charge_eq (l : Line n) : charge l.expand.code = l.cost := by
  cases l with
  | assign d e =>
    by_cases h : e.held = 0
    · obtain ⟨r, rfl⟩ := e.bare h
      rw [copy, cost, ite_eq_left h]
      apply Cost.ext; funext k; cases k <;> rfl
    · rw [assign_computed d e h, cost, ite_eq_right h, Expr.charge_eq]
  | store a e => simp only [expand, cost, charge_append, charge_one, Expr.charge_eq, bcost]

private theorem charge_eq (p : List (Line n)) : charge (p.flatMap (·.expand.code)) = cost p := by
  induction p with
  | nil => rfl
  | cons l p ih => rw [List.flatMap_cons, charge_append, l.charge_eq, ih]; rfl

private theorem steps (bs : List Basic) (s : MSt) :
    Steps (bs.map Instr.basic) 0 s (bs.map Instr.basic).length (run bs s) (charge bs) := by
  induction bs generalizing s with
  | nil => exact .refl
  | cons i bs ih =>
    have suffix : CodeAt ((i :: bs).map Instr.basic) 1 (bs.map Instr.basic) :=
      ⟨[.basic i], [], by simp, rfl⟩
    have tail := Steps.shift suffix (ih (execB i s))
    exact .step (i := .basic i) (c := bcost i) rfl rfl (tail.cast rfl (by simp; omega) rfl)

/-- The named projection includes *all* memory, not only loaded words.
The frame additionally covers untouched names and unused scratch. -/
structure Post (p : List (Line n)) (s t : MSt) : Prop where
  result : view n t = eval p (view n s)
  frame : ∀ r, (∀ l ∈ p, l.Spares r) → t.regs r = s.regs r

private theorem post (p : List (Line n)) (s : MSt) :
    Post p s (run (p.flatMap (·.expand.code)) s) := by
  induction p generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons l p ih =>
    rw [List.flatMap_cons, run_append]
    have first := l.correct s
    have rest := ih (run l.expand.code s)
    refine ⟨?_, ?_⟩
    · rw [rest.result, first.1]; rfl
    · intro r spare
      rw [List.forall_mem_cons] at spare
      exact (rest.frame r spare.2).trans (first.2 r spare.1)

variable {p : List (Line n)} {code : List Instr} {s t u v : MSt} {c d : Cost Res}

/-- The declared row count is determined by the direct source cost. -/
theorem rows (ok : lower p = some code) : code.length = (cost p).get .instr := by
  have count (bs : List Basic) : (charge bs).get .instr = bs.length := by
    induction bs with
    | nil => rfl
    | cons i bs ih =>
      have one : (bcost i).get .instr = 1 := by cases i <;> rfl
      change (bcost i + charge bs).get .instr = _
      rw [Cost.add_get, one, ih, Nat.add_comm, List.length_cons]
  rw [(lower_iff.mp ok).2.2.2.2, List.length_map, ← charge_eq, count]

/-- Every admitted program terminates at the end of the actual Form ISA
image, agrees with direct source evaluation and has exactly the source cost. -/
theorem lower_correct (ok : lower p = some code) (s : MSt) :
    ∃ t, Steps code 0 s code.length t (cost p) ∧ Post p s t := by
  obtain ⟨_, _, _, _, rfl⟩ := lower_iff.mp ok
  refine ⟨_, ?_, post p s⟩
  rw [← charge_eq]
  exact steps _ _

theorem lower_sound (ok : lower p = some code) (path : Steps code 0 s code.length t c) :
    Post p s t ∧ c = cost p := by
  obtain ⟨_, path', result⟩ := lower_correct ok s
  obtain ⟨rfl, rfl⟩ := Steps.det (fetch_end code) path path'
  exact ⟨result, rfl⟩

theorem Post.above (h : Post p s t) (ok : lower p = some code) (r : Nat) (high : 27 ≤ r) :
    t.regs r = s.regs r := by
  apply h.frame
  intro l hl
  have endp := Nat.le_trans ((lower_iff.mp ok).2.2.2.1 l hl).1 high
  refine ⟨?_, .inr endp⟩
  cases l with
  | assign d e => intro he; have : d.val = r := Option.some.inj he; omega
  | store => simp [Line.target]

/-- Initial scratch contents cannot affect any named result, any location
in memory, or the exact cost of any completed run. -/
theorem noninterference (ok : lower p = some code) (same : view n s = view n u)
    (left : Steps code 0 s code.length t c) (right : Steps code 0 u code.length v d) :
    view n t = view n v ∧ c = d := by
  obtain ⟨hl, rfl⟩ := lower_sound ok left
  obtain ⟨hr, rfl⟩ := lower_sound ok right
  rw [hl.result, hr.result, same]
  exact ⟨rfl, rfl⟩

end FormLang.Stage2.NamedScalar
