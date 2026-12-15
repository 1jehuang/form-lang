import FormLang.Stage2.TermKernelActions

/-!
Ordered word frames. Input is exactly `count :: op :: arg :: ...` with one
counted pair per action, not a list of terms, annotations or equality bits.
The result of a successful run includes all expanded declarations. Errors
report the caller-visible one-based declaration number.
-/
namespace FormLang.Stage2.TermKernel

inductive Mode where
  | small | hosted

def Mode.limit : Mode → Nat
  | .small => 131072
  | .hosted => 524288

/-- An upper bound on recursion depth *per rewrite*. This is intentionally
not an assertion about fitting the shared guest budget or heap. -/
def Mode.depth : Mode → Nat
  | .small => 48000000
  | .hosted => 192000000

/-- Commit kinds from the wire alone, skipping the operands. -/
def commits : List Nat → List Kind
  | op :: _ :: rest => emitted op ++ commits rest
  | _ => []

def run (fuel : Nat) : State → List Nat → Except Nat State
  | s, [] => .ok s
  | s, [_] => .error (s.globals.length + 1)
  | s, op :: arg :: rest =>
    match step fuel s op arg with
    | none => .error (s.globals.length + 1)
    | some t => run fuel t rest

def finish (s : State) : Except Nat (List Decl) :=
  if 0 < s.globals.length ∧ s.binders = [] ∧ s.stack = [] then .ok s.globals
  else .error (s.globals.length + 1)

/-- A standalone frame must contain exactly its declared pairs. In a larger
memory image this means taking only the slice from `pc` through `end - 1`. -/
def verifyWith (m : Mode) : List Nat → Except Nat (List Decl)
  | [] => .error 1
  | count :: actions =>
    if count ≤ m.limit ∧ actions.length = 2 * count then
      match run m.depth initial actions with
      | .error index => .error index
      | .ok s => finish s
    else .error 1

def verify (words : List Nat) : Except Nat (List Decl) := verifyWith .hosted words

/-- Guest output words, excluding any resource-failure simulation. -/
def verdict (m : Mode) (words : List Nat) : Nat × Nat :=
  match verifyWith m words with
  | .error index => (index, 0)
  | .ok ds => (ds.length, 1)

/-- `declared` is the expected number of globals, not the pair count. -/
def check (words : List Nat) (declared : Nat) : Bool :=
  match verify words with
  | .error _ => false
  | .ok ds => decide (ds.length = declared)

private theorem pairs {P : List Nat → Prop} (nil : P []) (single : ∀ n, P [n])
    (pair : ∀ op arg rest, P rest → P (op :: arg :: rest)) : ∀ words, P words
  | [] => nil
  | [n] => single n
  | op :: arg :: rest => pair op arg rest (pairs nil single pair rest)

variable {s t : State} {fuel count declared : Nat} {words actions pre post : List Nat}
  {m : Mode} {ds : List Decl}

/-- Applies to every completed prefix, including prefixes of rejected frames. -/
theorem run_sound (v : s.Valid) (ok : run fuel s words = .ok t) :
    Progress s t (commits words) := by
  induction words using pairs generalizing s with
  | nil => cases ok; exact .keep v rfl
  | single => contradiction
  | pair op arg rest ih =>
    rw [run] at ok
    split at ok <;> try contradiction
    rename_i mid next
    have p := step_sound v next
    exact p.trans (ih p.valid ok)

theorem run_aligned (ok : run fuel s words = .ok t) : words.length % 2 = 0 := by
  induction words using pairs generalizing s with
  | nil => rfl
  | single => contradiction
  | pair op arg rest ih =>
    rw [run] at ok
    split at ok <;> try contradiction
    have := ih ok
    simp only [List.length_cons]
    omega

/-- A suffix cannot repair a failed action or alter the interpretation of
an earlier pair. The cut may be anywhere between two actions. -/
theorem run_append (fuel : Nat) (s : State) (post : List Nat) (aligned : pre.length % 2 = 0) :
    run fuel s (pre ++ post) = match run fuel s pre with
      | .ok mid => run fuel mid post
      | .error n => .error n := by
  induction pre using pairs generalizing s with
  | nil => rfl
  | single => contradiction
  | pair op arg rest ih =>
    simp only [List.length_cons] at aligned
    simp only [List.cons_append, run]
    cases step fuel s op arg with
    | none => rfl
    | some mid => exact ih mid (by omega)

theorem run_split (aligned : pre.length % 2 = 0) (ok : run fuel s (pre ++ post) = .ok t) :
    ∃ mid, run fuel s pre = .ok mid ∧ run fuel mid post = .ok t := by
  rw [run_append fuel s post aligned] at ok
  split at ok <;> try contradiction
  exact ⟨_, ‹_›, ok⟩

theorem verifyWith_ok_iff : verifyWith m (count :: actions) = .ok ds ↔
    count ≤ m.limit ∧ actions.length = 2 * count ∧
    run m.depth initial actions = .ok ⟨ds, [], []⟩ ∧ 0 < ds.length := by
  rw [verifyWith]
  constructor
  · intro ok
    split at ok <;> try contradiction
    rename_i extent
    split at ok <;> try contradiction
    rename_i s ran
    unfold finish at ok
    split at ok <;> try contradiction
    rename_i final
    cases ok
    refine ⟨extent.1, extent.2, ?_, final.1⟩
    rw [ran, ← final.2.1, ← final.2.2]
  · rintro ⟨cap, length, ran, nonempty⟩
    simp [cap, length, ran, finish, nonempty]

theorem verifyWith_sound (ok : verifyWith m words = .ok ds) :
    0 < ds.length ∧ Checked ds ∧ ds.map Decl.kind = commits words.tail := by
  cases words with
  | nil => contradiction
  | cons count actions =>
    obtain ⟨_, _, ran, nonempty⟩ := verifyWith_ok_iff.mp ok
    have all := run_sound initial_valid ran
    obtain ⟨more, eq, kinds⟩ := all.extension
    change ds = more at eq
    exact ⟨nonempty, all.valid.checked, eq.symm ▸ kinds⟩

theorem verify_sound (ok : verify words = .ok ds) :
    0 < ds.length ∧ Checked ds ∧ ds.map Decl.kind = commits words.tail :=
  verifyWith_sound ok

theorem verdict_sound (ok : verdict m words = (declared, 1)) :
    ∃ ds, verifyWith m words = .ok ds ∧ ds.length = declared ∧ 0 < declared ∧
      Checked ds ∧ ds.map Decl.kind = commits words.tail := by
  cases accepted : verifyWith m words with
  | error index => rw [verdict, accepted] at ok; cases ok
  | ok rows =>
    rw [verdict, accepted] at ok
    cases ok
    exact ⟨rows, rfl, rfl, verifyWith_sound accepted⟩

theorem check_iff : check words declared = true ↔ verdict .hosted words = (declared, 1) := by
  unfold check verify verdict
  cases verifyWith .hosted words <;> simp

/-- Entirely executable antecedent. No supplied type derivation, comparison
certificate, callback-correctness premise, or untrusted initial environment. -/
theorem check_sound (ok : check words declared = true) :
    ∃ ds, verify words = .ok ds ∧ ds.length = declared ∧ 0 < declared ∧ Checked ds := by
  obtain ⟨ds, verified, size, pos, checked, _⟩ := verdict_sound (check_iff.mp ok)
  exact ⟨ds, verified, size, pos, checked⟩

/-- Every slot, with the actual commit kind in wire order, supplies closed
formation and witness derivations and both normality proofs. -/
theorem check_slot {i : Nat} (ok : check words declared = true)
    (pos : 0 < i) (le : i ≤ declared) :
    ∃ ds d, verify words = .ok ds ∧ ds[i-1]? = some d ∧
      (commits words.tail)[i-1]? = some d.kind ∧ Certified d := by
  obtain ⟨ds, verified, rfl, _, checked, order⟩ := verdict_sound (check_iff.mp ok)
  obtain ⟨d, hit, cert⟩ := checked.slot pos le
  exact ⟨ds, d, verified, hit, by rw [← order, List.getElem?_map, hit]; rfl, cert⟩

/-- Zero-based position in the list of commits, not the list of actions.
The opcode itself selects the proposition rule, not a caller-supplied tag. -/
theorem verify_theorem {i : Nat} (ok : verifyWith m words = .ok ds)
    (tag : (commits words.tail)[i]? = some .thm) :
    ∃ d, ds[i]? = some d ∧ Typing [] d.target (.sort 0) ∧ Typing [] d.witness d.target := by
  obtain ⟨_, checked, order⟩ := verifyWith_sound ok
  rw [← order, List.getElem?_map] at tag
  obtain ⟨d, hit, kind⟩ := Option.map_eq_some_iff.mp tag
  exact ⟨d, hit, (checked.mem (List.mem_of_getElem? hit)).theorem_typing kind⟩

end FormLang.Stage2.TermKernel
