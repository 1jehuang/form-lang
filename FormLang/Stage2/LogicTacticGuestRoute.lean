import FormLang.Stage2.LogicParserGuestStreams
import FormLang.Stage2.LogicSourceTactics

/-!
# Slot 12: the branch tree between `tactic` and `emit_step`

These are paths in the resolved program, not just a parser over tokens.
In particular argument errors on `at` take a different exit from ordinary
numeric argument errors. No well-formedness of either stream is used here.
-/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes ascii Keyword keywordKey keywordKey_iff)

variable {s t u : St} {p q : Cursor}

abbrev Pending (s : St) := s.mem 524286 = 1 ∧ s.mem 524287 = 0

/-- The parser can have written part of the frame before it halts. In
particular, a syntax error *after* `mp` can follow three stores. -/
def Rejected (p : Cursor) (s : St) :=
  ∃ t, Run p s B.halt t ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0

theorem Rejected.before (bad : Rejected q t) (pre : Run p s q t) : Rejected p s := by
  obtain ⟨_, tail, st, len⟩ := bad
  exact ⟨_, pre.trans tail, st, len⟩

theorem Rejected.stop (pending : Pending t) (run : Run p s B.halt t) : Rejected p s :=
  ⟨_, run, by rw [pending.1]; decide, pending.2⟩

theorem Rejected.incompatible (bad : Rejected p s) (ok : Success p s u) : False := by
  obtain ⟨_, run, err, _⟩ := bad
  exact ok.reject run err

abbrev word (s : St) := s.mem (s.regs R.tok)
abbrev key (s : St) := s.mem (word s + 3)
abbrev shift (s : St) := setReg s R.tok (s.regs R.tok + 1)
abbrev fetch (s : St) := shift (setReg s R.key (key s))
abbrev ask (s : St) (tag : Nat) := setReg (fetch s) R.tag tag

/-- Constants in source order. -/
def dispatch (k : Nat) : Option Nat :=
  if k = 28418324847 then some 0 else if k = 31106741492 then some 1 else
  if k = 27365241332 then some 2 else if k = 26274969209 then some 3 else
  if k = 26780431091 then some 4 else if k = 14064 then some 5 else
  if k = 1 then some 6 else if k = 12532 then some 7 else none

private def Routed (p : Cursor) (s : St) (v : Option Nat) :=
  Run p s (if v.isSome then B.arguments else B.halt) (setReg s R.tag (v.getD 7))

private theorem shadow (s : St) (m n : Nat) :
    setReg (setReg s R.tag m) R.tag n = setReg s R.tag n := by
  apply NamedScalar.State.ext
  · funext i
    by_cases eq : i = R.tag <;> simp [setReg, eq]
  · rfl

private theorem testKey {i k : Fin (2^64)} {v : Option Nat}
    (tail : Routed p (setReg s R.tag i.val) v) :
    Routed (.scalar (.assign R.tag (.lit i)) ::
       .branch ⟨.reg R.key, .eq, .lit k⟩ Label.arguments.bytes :: p)
       s (if s.regs R.key = k.val then some i.val else v) := by
  unfold Routed at *
  split
  · rename_i hit
    exact .assign (.yes (decide_eq_true hit) .refl)
  · rename_i miss
    rw [shadow] at tail
    exact .assign (.no (decide_eq_false miss) tail)

private theorem finalKey (s : St) :
    Routed (B.tactic.drop 18) s (if s.regs R.key = 12532 then some 7 else none) := by
  split
  · rename_i hit
    exact .assign (.no (decide_eq_false (fun ne => ne hit)) (.label .refl))
  · rename_i miss
    exact .assign (.yes (decide_eq_true miss) .refl)

private theorem dispatch_run (s : St) :
    Routed (B.tactic.drop 4) s (dispatch (s.regs R.key)) :=
  testKey (testKey (testKey (testKey (testKey (testKey (testKey (finalKey _)))))))

variable {tag : Nat}

theorem ask_run (room : s.regs R.n < 8192) (name : 3000000 ≤ word s)
    (hit : dispatch (key s) = some tag) : Run B.tactic s B.arguments (ask s tag) := by
  have path := dispatch_run (fetch s)
  change Routed _ _ (dispatch (key s)) at path
  rw [hit] at path
  exact .no (decide_eq_false (Nat.not_le.mpr room)) (.no (decide_eq_false (Nat.not_lt.mpr name))
    (.assign (.assign path)))

theorem ask_guards (pending : Pending s) (pass : ¬Rejected B.tactic s) :
    s.regs R.n < 8192 ∧ 3000000 ≤ word s ∧ ∃ tag, dispatch (key s) = some tag := by
  by_cases full : s.regs R.n ≥ 8192
  · exact False.elim (pass (.stop pending (.yes (decide_eq_true full) .refl)))
  by_cases invalid : word s < 3000000
  · exact False.elim (pass (.stop pending (.no (decide_eq_false full)
      (.yes (decide_eq_true invalid) .refl))))
  refine ⟨Nat.lt_of_not_ge full, Nat.le_of_not_gt invalid, ?_⟩
  cases eq : dispatch (key s) with
  | some tag => exact ⟨_, rfl⟩
  | none =>
    have path := dispatch_run (fetch s)
    change Routed _ _ (dispatch (key s)) at path
    rw [eq] at path
    exact False.elim (pass (.stop (t := ask s 7) pending (.no (decide_eq_false full)
      (.no (decide_eq_false invalid) (.assign (.assign path))))))

inductive Mnemonic : Bytes → Nat → Prop where
  | intro : Mnemonic (ascii "intro") 0
  | split : Mnemonic (ascii "split") 1
  | exact : Mnemonic (ascii "exact") 2
  | apply : Mnemonic (ascii "apply") 3
  | cases : Mnemonic (ascii "cases") 4
  | mp : Mnemonic (ascii "mp") 5
  | generalize : Mnemonic (ascii "generalize") 6
  | atIndex : Mnemonic (ascii "at") 7

theorem Mnemonic.dispatch_eq {w : Bytes} (m : Mnemonic w tag) :
    dispatch (keywordKey w) = some tag := by cases m <;> decide

private theorem branch_sound {k code a : Nat} {w : Bytes} {rest : Option Nat}
    (kw : Keyword w code) (cmd : Mnemonic w a)
    (hit : (if k = code then some a else rest) = some tag)
    (tail : rest = some tag → ∃ v, Keyword v k ∧ Mnemonic v tag) :
    ∃ v, Keyword v k ∧ Mnemonic v tag := by
  split at hit
  · subst k; cases hit; exact ⟨w, kw, cmd⟩
  · exact tail hit

private theorem dispatch_sound {k : Nat} (hit : dispatch k = some tag) :
    ∃ w, Keyword w k ∧ Mnemonic w tag :=
  branch_sound .intro .intro hit fun h => branch_sound .split .split h fun h =>
  branch_sound .exact .exact h fun h => branch_sound .apply .apply h fun h =>
  branch_sound .cases .cases h fun h => branch_sound .mp .mp h fun h =>
  branch_sound .generalize .generalize h fun h => branch_sound .atIndex .atIndex h nofun

theorem mnemonic_iff {w : Bytes} (valid : LogicSource.Identifier w) :
    dispatch (keywordKey w) = some tag ↔ Mnemonic w tag := by
  refine ⟨fun hit => ?_, Mnemonic.dispatch_eq⟩
  obtain ⟨op, kw, tag⟩ := dispatch_sound hit
  rw [(keywordKey_iff valid kw).mp rfl]
  exact tag

end FormLang.Stage2.LogicParserGuest.Tactics
