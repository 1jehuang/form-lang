import FormLang.Stage2.NamedControlBranch

/-!
# Named control source paths and their exact ISA executions

A source cursor is the remaining list of statements, not a row address.
A jump names a definition and resumes just after it. The source state has
no instruction image, temporary registers, table, or precomputed addresses.
Finite paths, including prefixes of loops, simulate forward. Conversely,
termination at the end of the ISA image implies a complete source path.
-/
namespace FormLang.Stage2.NamedControl
open Isa
open NamedScalar (State Line view)
open NamedParse (Bytes)

variable {n : Nat}

inductive Step (p : List (Cmd n)) :
    List (Cmd n) → State n → List (Cmd n) → State n → Cost Res → Prop where
  | scalar {l rest s} : Step p (.scalar l :: rest) s rest (l.eval s) l.cost
  | label {x rest s} : Step p (.label x :: rest) s rest s 0
  | jump {pre x next rest s} (defn : p = pre ++ .label x :: next) :
      Step p (.jump x :: rest) s next s brC
  | yes {pre x next rest s a} (defn : p = pre ++ .label x :: next) (hit : a.holds s = true) :
      Step p (.branch a x :: rest) s next s (a.cost true)
  | no {x rest s a} (miss : a.holds s = false) :
      Step p (.branch a x :: rest) s rest s (a.cost false)

inductive Path (p : List (Cmd n)) :
    List (Cmd n) → State n → List (Cmd n) → State n → Cost Res → Prop where
  | refl {q s} : Path p q s q s 0
  | step {q a r b u d c k} : Step p q a r b c → Path p r b u d k → Path p q a u d (c+k)

def Here (p q : List (Cmd n)) : Prop := ∃ pre, p = pre ++ q

def offset (p q : List (Cmd n)) : Nat := size p - size q

variable {p q r pre rest : List (Cmd n)} {l : Cmd n} {x : Bytes} {a b : State n}
  {s t : MSt} {code : List Instr} {c : Cost Res}

theorem offset_at (eq : p = pre ++ q) : offset p q = size pre := by
  rw [eq, offset, size_append, Nat.add_sub_cancel]

private theorem offset_next (eq : p = pre ++ l :: rest) : offset p rest = size pre + l.width := by
  rw [eq, offset, size_append, size]; omega

private theorem here_next (eq : p = pre ++ l :: rest) : Here p rest :=
  ⟨pre ++ [l], by rw [eq, List.append_assoc]; rfl⟩

private theorem lands (ok : Valid p) (defn : p = pre ++ .label x :: rest) :
    target p x = offset p rest := by
  rw [offset_next defn, show (Cmd.label (n := n) x).width = 0 by rfl, Nat.add_zero, defn]
  exact target_eq _ _ _ (defn ▸ ok.distinct)

private theorem scalar_run (ok : Valid p) {line : Line n} (mem : Cmd.scalar line ∈ p)
    (s : MSt) {k : Nat} (placed : CodeAt code k (line.expand.code.map Instr.basic)) :
    ∃ t, Steps code k s (↑(k + (Cmd.scalar line).width) : Int) t line.cost ∧
      view n t = line.eval (view n s) := by
  have limits : n + line.need ≤ 27 ∧ line.depth ≤ 16 := ok.limits _ mem
  have simple : NamedScalar.lower [line] = some (line.expand.code.map Instr.basic) :=
    NamedScalar.lower_iff.mpr ⟨ok.nonempty, ok.homes, by simp,
      List.forall_mem_singleton.mpr limits, by simp⟩
  obtain ⟨t, path, post⟩ := NamedScalar.lower_correct simple s
  simp only [NamedScalar.cost, List.foldr_cons, List.foldr_nil, Cost.add_zero] at path
  refine ⟨t, (path.shift placed).cast (by simp) ?_ rfl, post.result⟩
  simp [Cmd.width, Cmd.fixed, Cmd.uses]

/-- In particular this theorem treats the false edge of a conditional
without requiring that the condition or a scratch value be stipulated. -/
theorem Step.simulate (step : Step p q a r b c) (ok : Valid p) (here : Here p q)
    (rep : view n s = a) : Here p r ∧
    ∃ t, Steps (render p) (offset p q) s (offset p r) t c ∧ view n t = b := by
  obtain ⟨before, eq⟩ := here
  subst a
  cases step with
  | scalar =>
    rw [offset_at eq, offset_next eq]
    exact ⟨here_next eq, scalar_run ok (by rw [eq]; simp) s (code_at eq)⟩
  | label =>
    rw [offset_at eq, offset_next eq]
    exact ⟨here_next eq, s, .refl, rfl⟩
  | jump defn =>
    rw [offset_at eq, ← lands ok defn]
    exact ⟨here_next defn, s, edge_run s (code_at eq) rfl, rfl⟩
  | @yes _ x _ _ _ a defn hit =>
    obtain ⟨t, path, frame⟩ := a.correct (k := size before) (dest := target p x) s (code_at eq)
    rw [hit, ite_eq_left rfl, lands ok defn] at path
    rw [offset_at eq]
    exact ⟨here_next defn, t, path, frame⟩
  | @no x _ _ a miss =>
    obtain ⟨t, path, frame⟩ := a.correct (k := size before) (dest := target p x) s (code_at eq)
    rw [miss, ite_eq_right (by decide), Nat.add_assoc] at path
    rw [offset_at eq, offset_next eq]
    exact ⟨here_next eq, t, path, frame⟩

theorem Path.simulate (path : Path p q a r b c) (ok : Valid p) (here : Here p q)
    (rep : view n s = a) : Here p r ∧
    ∃ t, Steps (render p) (offset p q) s (offset p r) t c ∧ view n t = b := by
  induction path generalizing s with
  | refl => exact ⟨here, s, .refl, rep⟩
  | step one _ ih =>
    obtain ⟨next, mid, first, eq⟩ := one.simulate ok here rep
    obtain ⟨last, t, rest, result⟩ := ih next eq
    exact ⟨last, t, first.trans rest, result⟩

theorem lower_correct (ok : lower p = some code) (path : Path p p (view n s) [] b c) :
    ∃ t, Steps code 0 s code.length t c ∧ view n t = b := by
  obtain ⟨valid, rfl⟩ := lower_iff.mp ok
  obtain ⟨_, t, run, result⟩ := path.simulate valid ⟨[], rfl⟩ (s := s) rfl
  exact ⟨t, run.cast (by simp [offset]) (by simp [offset, size, length_render]) rfl, result⟩

private theorem progress (ok : Valid p) (here : Here p (l :: rest)) (s : State n) :
    ∃ q u d, Step p (l :: rest) s q u d := by
  have found (x : Bytes) (h : l.uses = some x) : ∃ pre post, p = pre ++ .label x :: post := by
    obtain ⟨before, eq⟩ := here
    have used : x ∈ references p := List.mem_filterMap.mpr ⟨l, by rw [eq]; simp, h⟩
    exact List.mem_iff_append.mp (label_mem.mp (ok.bound x used))
  cases l with
  | label => exact ⟨_, _, _, .label⟩
  | scalar => exact ⟨_, _, _, .scalar⟩
  | jump x =>
    obtain ⟨_, _, defn⟩ := found x rfl
    exact ⟨_, _, _, .jump defn⟩
  | branch a x =>
    obtain ⟨_, _, defn⟩ := found x rfl
    cases h : a.holds s with
    | true => exact ⟨_, _, _, .yes defn h⟩
    | false => exact ⟨_, _, _, .no h⟩

private theorem Step.moves (step : Step p q a r b c) : 0 < c.get .instr ∨ r.length < q.length := by
  cases step with
  | label | scalar | no => exact .inr (Nat.lt_succ_self _)
  | jump => exact .inl (by decide)
  | yes =>
    left
    simp only [Test.cost, Cost.add_get, gateCost, Bool.or_true, ↓reduceIte]
    have h : brC.get .instr = 1 := rfl
    omega

/-- A finite machine prefix starting from the same state must lie on any
path to the halt PC. This does not assume the prefix is nonempty. -/
private theorem after_prefix {i j : Int} {mid : MSt} {d : Cost Res}
    (first : Steps code i s j mid c) (whole : Steps code i s code.length t d) :
    ∃ k, Steps code j mid code.length t k ∧ d = c + k := by
  induction first generalizing d with
  | refl => exact ⟨d, whole, (Cost.zero_add d).symm⟩
  | step hf hs _ ih =>
    cases whole with
    | refl => rw [fetch_end] at hf; contradiction
    | step hf' hs' tail =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      obtain ⟨k, run, rfl⟩ := ih tail
      exact ⟨k, run, (Cost.add_assoc ..).symm⟩

private theorem reflect_path {q : List (Cmd n)} {s : MSt} {c : Cost Res}
    (ok : Valid p) (here : Here p q)
    (whole : Steps (render p) (offset p q) s (render p).length t c) :
    Path p q (view n s) [] (view n t) c := by
  cases q with
  | nil =>
    have endpc : offset p [] = (render p).length := by simp [offset, length_render, size]
    rw [endpc] at whole
    obtain ⟨rfl, rfl⟩ := Steps.det (fetch_end _) whole .refl
    exact .refl
  | cons l q =>
    obtain ⟨next, u, d, step⟩ := progress ok here (view n s)
    obtain ⟨there, mid, path, eq⟩ := step.simulate ok here (s := s) rfl
    obtain ⟨k, tail, cost⟩ := after_prefix path whole
    have rest := reflect_path ok there tail
    rw [eq] at rest
    rw [cost]
    exact .step step rest
termination_by (c.get .instr, q.length)
decreasing_by
  have h := step.moves
  rw [cost, Cost.add_get]
  rcases h with pos | shorter
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases pos : 0 < d.get .instr
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show d.get .instr = 0 by omega, Nat.zero_add]
      apply Prod.Lex.right
      subst_vars
      exact shorter

/-- No assumption of termination or acyclicity in the reverse direction. -/
theorem lower_sound (ok : lower p = some code) (path : Steps code 0 s code.length t c) :
    Path p p (view n s) [] (view n t) c := by
  obtain ⟨valid, rfl⟩ := lower_iff.mp ok
  exact reflect_path valid ⟨[], rfl⟩ (path.cast (by simp [offset]) rfl rfl)

theorem terminates_iff (ok : lower p = some code) (s : MSt) (b : State n) (c : Cost Res) :
    Path p p (view n s) [] b c ↔ ∃ t, Steps code 0 s code.length t c ∧ view n t = b := by
  refine ⟨lower_correct ok, ?_⟩
  rintro ⟨_, path, rfl⟩
  exact lower_sound ok path

theorem noninterference {u v : MSt} {d : Cost Res} (ok : lower p = some code)
    (same : view n s = view n u) (left : Steps code 0 s code.length t c)
    (right : Steps code 0 u code.length v d) : view n t = view n v ∧ c = d := by
  have src := lower_sound ok left
  rw [same] at src
  obtain ⟨t', run, result⟩ := lower_correct ok src
  obtain ⟨rfl, rfl⟩ := Steps.det (fetch_end _) run right
  exact ⟨result.symm, rfl⟩

end FormLang.Stage2.NamedControl
