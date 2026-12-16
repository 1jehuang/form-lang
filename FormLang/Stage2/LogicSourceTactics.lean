import FormLang.Stage2.LogicSourceLex
import FormLang.Stage2.LogicCheck

/-!
The script half of `bootstrap/logic_source.form`. Induction is an optional
prefix, not a tactic. Generalization numbers are global to a *single* proof.
`at` must refer to an earlier generalization by name. Accessibility within
the current branch is checked later by `LogicCheck.step`.
-/
namespace FormLang.Stage2.LogicSource
open LogicCheck

/-- Exact commands and the eigenvariable environment before and after one
command, in order of introduction. Numeric limits belong to `Lex`. -/
inductive Command (names : List Bytes) : Tokens → Tactic → List Bytes → Prop where
  | intro : Command names [.name (ascii "intro")] .intro names
  | split : Command names [.name (ascii "split")] .split names
  | exact {h} : Command names [.name (ascii "exact"), .number h] (.exact h) names
  | apply {h} : Command names [.name (ascii "apply"), .number h] (.apply h) names
  | cases {h} : Command names [.name (ascii "cases"), .number h] (.cases h) names
  | mp {h k} : Command names [.name (ascii "mp"), .number h, .number k] (.mp h k) names
  | generalize {w} : w ∉ names → Command names [.name (ascii "generalize"), .name w]
      (.generalize (names.length + 1)) (names ++ [w])
  | atIndex {h w} : w ∈ names → Command names [.name (ascii "at"), .number h, .name w]
      (.atIndex h (names.idxOf w + 1)) names

/-- Nonempty, with exactly one semicolon *between* commands. -/
inductive Steps : List Bytes → Tokens → List Tactic → Prop where
  | last {names cmd t next} : Command names cmd t next → Steps names cmd [t]
  | more {names cmd t next ts rest} : Command names cmd t next → Steps next ts rest →
      Steps names (cmd ++ .semi :: ts) (t :: rest)

inductive Proof : Tokens → Option Nat → List Tactic → Prop where
  | direct {ts steps} : Steps [] ts steps → Proof ts none steps
  | induction {w ts steps} : Steps [] ts steps →
      Proof (.name (ascii "induction") :: .name w :: .semi :: ts) (some (ident w)) steps

private def readCommand (names : List Bytes) : Tokens → Option (Tactic × List Bytes)
  | [.name op] =>
    if op = ascii "intro" then some (.intro, names)
    else if op = ascii "split" then some (.split, names)
    else none
  | [.name op, .number h] =>
    if op = ascii "exact" then some (.exact h, names)
    else if op = ascii "apply" then some (.apply h, names)
    else if op = ascii "cases" then some (.cases h, names)
    else none
  | [.name op, .number h, .number k] =>
    if op = ascii "mp" then some (.mp h k, names) else none
  | [.name op, .name w] =>
    if op = ascii "generalize" ∧ w ∉ names then
      some (.generalize (names.length + 1), names ++ [w])
    else none
  | [.name op, .number h, .name w] =>
    if op = ascii "at" ∧ w ∈ names then some (.atIndex h (names.idxOf w + 1), names)
    else none
  | _ => none

private def notSemi (t : Token) := t != .semi

private def readSteps : Nat → List Bytes → Tokens → Option (List Tactic)
  | 0, _, _ => none
  | n+1, names, ts => do
    let (t, next) ← readCommand names (ts.takeWhile notSemi)
    match ts.dropWhile notSemi with
    | [] => return [t]
    | .semi :: more => (readSteps n next more).map (t :: ·)
    | _ => none

def tactics (ts : Tokens) : Option (Option Nat × List Tactic) :=
  if ts.head? = some (.name (ascii "induction")) then
    match ts with
    | _ :: .name w :: .semi :: more => (readSteps 8192 [] more).map (some (ident w), ·)
    | _ => none
  else (readSteps 8192 [] ts).map (none, ·)

private theorem Command.complete {names cmd t next} (h : Command names cmd t next) :
    readCommand names cmd = some (t, next) := by
  cases h with
  | generalize fresh => simp [readCommand, fresh]
  | atIndex earlier => simp [readCommand, earlier]
  | _ => rfl

private theorem readCommand_sound {names cmd t next} (ok : readCommand names cmd = some (t, next)) :
    Command names cmd t next := by
  unfold readCommand at ok
  split at ok
  · split at ok
    · subst_vars; cases ok; exact .intro
    · split at ok; case isFalse => cases ok
      subst_vars; cases ok; exact .split
  · split at ok
    · subst_vars; cases ok; exact .exact
    · split at ok
      · subst_vars; cases ok; exact .apply
      · split at ok; case isFalse => cases ok
        subst_vars; cases ok; exact .cases
  · split at ok; case isFalse => cases ok
    subst_vars; cases ok; exact .mp
  · split at ok; case isFalse => cases ok
    rename_i h
    obtain ⟨rfl, fresh⟩ := h
    cases ok
    exact .generalize fresh
  · split at ok; case isFalse => cases ok
    rename_i h
    obtain ⟨rfl, earlier⟩ := h
    cases ok
    exact .atIndex earlier
  · cases ok

private theorem Command.no_semi {names cmd t next} (h : Command names cmd t next) :
    ∀ a ∈ cmd, notSemi a = true := by
  cases h <;> simp [notSemi]

private theorem Steps.not_induction {names ts steps} (h : Steps names ts steps) :
    ts.head? ≠ some (.name (ascii "induction")) := by
  cases h with
  | last cmd | more cmd _ => cases cmd <;> simp only [List.cons_append, List.head?_cons] <;> decide

theorem Steps.nonempty {names ts steps} (h : Steps names ts steps) : 0 < steps.length := by
  cases h <;> simp

theorem Proof.nonempty {ts ind steps} (h : Proof ts ind steps) : 0 < steps.length := by
  cases h with
  | direct h | induction h => exact h.nonempty

private theorem readSteps_sound {n names ts steps} (ok : readSteps n names ts = some steps) :
    Steps names ts steps ∧ steps.length ≤ n := by
  induction n generalizing names ts steps with
  | zero => contradiction
  | succ n ih =>
    rw [readSteps] at ok
    obtain ⟨⟨t, next⟩, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    have cmd := readCommand_sound found
    have join := List.takeWhile_append_dropWhile (p := notSemi) (l := ts)
    dsimp only at eq
    split at eq
    · rename_i stop
      cases eq
      rw [stop, List.append_nil] at join
      rw [join] at cmd
      exact ⟨.last cmd, by simp⟩
    · rename_i more suffix
      obtain ⟨rest, tail, rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨h, bound⟩ := ih tail
      rw [suffix] at join
      exact ⟨join ▸ Steps.more cmd h, Nat.succ_le_succ bound⟩
    · contradiction

private theorem Steps.complete {names ts steps} (h : Steps names ts steps) (n : Nat)
    (bound : steps.length ≤ n) : readSteps n names ts = some steps := by
  induction h generalizing n with
  | last cmd =>
    cases n with
    | zero => simp at bound
    | succ n =>
      have take := List.takeWhile_append_of_pos (l₂ := []) cmd.no_semi
      have drop := List.dropWhile_append_of_pos (l₂ := []) cmd.no_semi
      simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at take drop
      rw [readSteps, take, drop, cmd.complete]
      rfl
  | more cmd _ ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      rw [readSteps, List.takeWhile_append_of_pos cmd.no_semi,
        List.dropWhile_append_of_pos cmd.no_semi]
      simp only [List.takeWhile_cons, List.dropWhile_cons, show notSemi .semi = false by rfl,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, cmd.complete,
        Bind.bind, Option.bind, ih n (Nat.le_of_succ_le_succ bound), Option.map_some]

theorem tactics_iff {ts ind steps} :
    tactics ts = some (ind, steps) ↔ Proof ts ind steps ∧ steps.length ≤ 8192 := by
  constructor
  · intro ok
    unfold tactics at ok
    split at ok
    · rename_i first
      split at ok <;> try contradiction
      obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      cases first
      obtain ⟨h, count⟩ := readSteps_sound found
      exact ⟨.induction h, count⟩
    · obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨h, count⟩ := readSteps_sound found
      exact ⟨.direct h, count⟩
  · rintro ⟨h, count⟩
    cases h with
    | direct h => unfold tactics; rw [ite_eq_right h.not_induction, h.complete _ count]; rfl
    | induction h => simp only [tactics, List.head?_cons, ↓reduceIte, h.complete _ count, Option.map_some]

/-- Lookup is by the full spelling at the emitted one-based position. -/
theorem Command.at_lookup {names cmd h i next} (c : Command names cmd (.atIndex h i) next) :
    ∃ w, cmd = [.name (ascii "at"), .number h, .name w] ∧ 0 < i ∧ names[i-1]? = some w := by
  cases c with
  | atIndex earlier =>
    have lt := List.idxOf_lt_length_of_mem earlier
    exact ⟨_, rfl, by omega, by rw [Nat.add_sub_cancel, List.getElem?_eq_getElem lt,
      List.getElem_idxOf lt]⟩

/-- Generalizations receive successive positive numbers, and `at` only uses
already issued numbers. This is distinct from the checker's ancestry guard. -/
def Numbered (used : Nat) : List Tactic → Prop
  | [] => True
  | .generalize i :: ts => i = used + 1 ∧ Numbered (used + 1) ts
  | .atIndex _ i :: ts => 0 < i ∧ i ≤ used ∧ Numbered used ts
  | _ :: ts => Numbered used ts

private theorem Command.numbered {names cmd t next ts} (h : Command names cmd t next)
    (rest : Numbered next.length ts) : Numbered names.length (t :: ts) := by
  cases h with
  | generalize => exact ⟨rfl, by simpa using rest⟩
  | atIndex earlier => exact ⟨Nat.succ_pos _, List.idxOf_lt_length_of_mem earlier, rest⟩
  | _ => exact rest

theorem Steps.numbered {names ts steps} (h : Steps names ts steps) : Numbered names.length steps := by
  induction h with
  | last cmd => exact cmd.numbered True.intro
  | more cmd _ ih => exact cmd.numbered ih

theorem Proof.numbered {ts ind steps} (h : Proof ts ind steps) : Numbered 0 steps := by
  cases h with
  | direct h | induction h => exact h.numbered

/-- Canonical payload including both unused argument words, no header. -/
def encode : Tactic → List Nat
  | .intro => [0,0,0]
  | .split => [1,0,0]
  | .exact h => [2,h,0]
  | .apply h => [3,h,0]
  | .cases h => [4,h,0]
  | .mp h k => [5,h,k]
  | .generalize i => [6,0,i]
  | .atIndex h i => [7,h,i]

def pack (ts : List Tactic) := ts.flatMap encode

theorem encode_length (t : Tactic) : (encode t).length = 3 := by cases t <;> rfl

theorem pack_length (ts : List Tactic) : (pack ts).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold pack at *
    simp only [List.flatMap_cons, List.length_append, encode_length, ih, List.length_cons]
    omega

private theorem word_at (pre payload : Frame) (j : Nat) :
    word (pre ++ payload) (base + pre.length + j) = payload[j]? := by
  unfold word
  rw [ite_eq_left (by omega), List.getElem?_append_right (by omega)]
  congr 1
  omega

private theorem decode_head (pre : Frame) (t : Tactic) (tail : Frame) :
    (triple (pre ++ (encode t ++ tail)) (base + pre.length)).bind decode = some t := by
  have first := word_at pre (encode t ++ tail) 0
  rw [Nat.add_zero] at first
  rw [triple, first, word_at, word_at]
  cases t <;> rfl

private theorem decode_pack (pre tail : Frame) (ts : List Tactic) :
    (List.range ts.length).mapM (fun i =>
      (triple (pre ++ (pack ts ++ tail)) (base + pre.length + 3*i)).bind decode) = some ts := by
  induction ts generalizing pre with
  | nil => rfl
  | cons t ts ih =>
    have emit : pack (t :: ts) ++ tail = encode t ++ (pack ts ++ tail) := by
      simp only [pack, List.flatMap_cons, List.append_assoc]
    have addr (i : Nat) : base + pre.length + 3*i.succ = base + (pre ++ encode t).length + 3*i := by
      rw [List.length_append, encode_length]
      omega
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, emit,
      Nat.mul_zero, Nat.add_zero, decode_head, ← List.append_assoc pre]
    simp only [Function.comp_def, addr, ih]
    rfl

/-- Reading the declared number of triples yields exactly the parsed script,
regardless of the relocated root or the subsequent DAG and table words. -/
theorem pack_script {steps : List Tactic} (bound : steps.length ≤ 8192) (root : Nat) (tail : Frame) :
    script (steps.length :: root :: (pack steps ++ tail)) = some steps := by
  simp only [script, List.getElem?_cons_zero, Bind.bind, Option.bind, guard, bound, ↓reduceIte,
    Pure.pure]
  exact decode_pack [steps.length, root] tail steps

end FormLang.Stage2.LogicSource
