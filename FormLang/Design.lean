import FormLang.Compiler

/-!
# The language design is sound and zero-overhead

* `progress`: structured programs without loops or asm always run (no stuck
  states, no undefined behaviour).
* `no_free_lunch`: every executed instruction is charged; asm-free statements
  always cost at least one instruction, and control flow is never free.
* `language_complete`: **cost-completeness of the language over the ISA**. Every
  ISA program (any jumps at all) is expressible in the language at exactly the
  same behaviour and cost.
* `optimal_on_isa`: optimal among source programs ⇒ optimal among *all* machine
  programs. Optimal in the language means optimal on the machine.
* Certified checkers: a checker is sound by carrying a proof; example: a
  store-freedom checker whose acceptance proves zero stores on the machine.
* Certified rewrites: optimizations must prove they keep behaviour and never
  raise cost; dead-store elimination and congruence under sequencing proven.
-/

set_option linter.deprecated false

namespace FormLang.Isa

/-! ## Progress -/

def Structured : Stmt → Prop
  | .basic _ => True
  | .seq s t => Structured s ∧ Structured t
  | .ifz _ s t => Structured s ∧ Structured t
  | .whilenz .. => False
  | .asm _ => False

theorem progress : ∀ s, Structured s → ∀ st, ∃ st' c, Eval s st st' c
  | .basic _, _, _ => ⟨_, _, .basic⟩
  | .seq s t, ⟨hs, ht⟩, st => by
    obtain ⟨st1, c1, h1⟩ := progress s hs st
    obtain ⟨st2, c2, h2⟩ := progress t ht st1
    exact ⟨_, _, .seq h1 h2⟩
  | .ifz r s t, ⟨hs, ht⟩, st => by
    by_cases hz : st.regs r = 0
    · obtain ⟨st', c, h⟩ := progress s hs st; exact ⟨_, _, .ifz_z hz h⟩
    · obtain ⟨st', c, h⟩ := progress t ht st; exact ⟨_, _, .ifz_nz hz h⟩

/-! ## No free lunch -/

theorem stepI_instr (i : Instr) (pc : Int) (s : MSt) : (stepI i pc s).2.2.get .instr = 1 := by
  cases i with
  | basic b => cases b <;> rfl
  | bz => rfl
  | jmp => rfl

def AsmFree : Stmt → Prop
  | .basic _ => True
  | .seq s t => AsmFree s ∧ AsmFree t
  | .ifz _ s t => AsmFree s ∧ AsmFree t
  | .whilenz _ s => AsmFree s
  | .asm _ => False

theorem no_free_lunch {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    AsmFree s → 0 < c.get .instr := by
  induction h with
  | @basic b => intro; cases b <;> exact Nat.zero_lt_one
  | seq _ _ ih1 _ => intro ⟨h1, _⟩; have := ih1 h1; simp only [Cost.add_get]; omega
  | ifz_z => intro; simp only [Cost.add_get]; show 0 < 1 + _; omega
  | ifz_nz => intro; simp only [Cost.add_get]; show 0 < 1 + _ + 1; omega
  | w_z => intro; decide
  | w_nz => intro; simp only [Cost.add_get]; show 0 < 1 + _ + 1 + _; omega
  | asm => intro h; exact h.elim

/-! ## Cost-completeness of the language and optimality on the machine -/

/-- A machine program's behaviour: a run from pc 0 to its end. -/
def MRun (D : List Instr) (st st' : MSt) (c : Cost Res) : Prop := Steps D 0 st D.length st' c

/-- **The language is cost-complete over the ISA**: every machine program has a
source program with exactly the same runs, same states, same costs. -/
theorem language_complete (D : List Instr) :
    ∃ s : Stmt, ∀ st st' c, Eval s st st' c ↔ MRun D st st' c :=
  ⟨.asm D, fun _ _ _ => ⟨fun | .asm h => h, fun h => .asm h⟩⟩

/-- Total programs meeting a specification. -/
def SMeets (spec : MSt → MSt → Prop) (s : Stmt) : Prop :=
  ∀ st, ∃ st' c, Eval s st st' c ∧ spec st st'

def MMeets (spec : MSt → MSt → Prop) (D : List Instr) : Prop :=
  ∀ st, ∃ st' c, MRun D st st' c ∧ spec st st'

/-- Optimal among source programs: every competitor's run costs at least as much. -/
def SOptimal (spec : MSt → MSt → Prop) (s : Stmt) : Prop :=
  SMeets spec s ∧ ∀ t, SMeets spec t → ∀ st st1 st2 c1 c2,
    Eval s st st1 c1 → Eval t st st2 c2 → c1 ≤ c2

def MOptimal (spec : MSt → MSt → Prop) (D : List Instr) : Prop :=
  MMeets spec D ∧ ∀ D', MMeets spec D' → ∀ st st1 st2 c1 c2,
    MRun D st st1 c1 → MRun D' st st2 c2 → c1 ≤ c2

/-- **Optimal in the language ⇒ optimal on the machine**, over every machine
program, including hand-written assembly with arbitrary jumps. -/
theorem optimal_on_isa {spec : MSt → MSt → Prop} {s : Stmt} (h : SOptimal spec s) :
    MOptimal spec (compile s) := by
  refine ⟨fun st => ?_, fun D' hD' st st1 st2 c1 c2 h1 h2 => ?_⟩
  · obtain ⟨st', c, he, hs⟩ := h.1 st
    exact ⟨st', c, compile_run he, hs⟩
  · obtain ⟨st0, c0, he, _⟩ := h.1 st
    obtain ⟨e1, e2⟩ := machine_eq_source he h1
    subst e1 e2
    have hD : SMeets spec (.asm D') := fun st => by
      obtain ⟨st', c, hr, hs⟩ := hD' st
      exact ⟨st', c, .asm hr, hs⟩
    exact h.2 (.asm D') hD st _ _ _ _ he (.asm h2)

/-! ## Certified checkers -/

/-- A checker is a decision procedure plus a proof that acceptance implies the property. -/
structure Checker (α : Type) (P : α → Prop) where
  check : α → Bool
  sound : ∀ a, check a = true → P a

/-- Checkers compose; no checker is trusted beyond its proof. -/
def Checker.both {α : Type} {P Q : α → Prop} (c1 : Checker α P) (c2 : Checker α Q) :
    Checker α (fun a => P a ∧ Q a) where
  check a := c1.check a && c2.check a
  sound a h := by
    simp only [Bool.and_eq_true] at h
    exact ⟨c1.sound a h.1, c2.sound a h.2⟩

def noStoreB : Basic → Bool
  | .st .. | .stw .. => false
  | _ => true

def noStoreI : Instr → Bool
  | .basic b => noStoreB b
  | _ => true

def storeFree : Stmt → Bool
  | .basic b => noStoreB b
  | .seq s t => storeFree s && storeFree t
  | .ifz _ s t => storeFree s && storeFree t
  | .whilenz _ s => storeFree s
  | .asm D => D.all noStoreI

theorem steps_noStore {D : List Instr} (hD : D.all noStoreI = true) {a b : Int} {s s' : MSt}
    {c : Cost Res} (h : Steps D a s b s' c) : c.get .store = 0 := by
  induction h with
  | refl => rfl
  | @step pc s i pc' s' c _ _ _ hf hs _ ih =>
    have hi : noStoreI i = true := List.all_eq_true.mp hD i (fetch_mem hf)
    have hc : c = (stepI i pc s).2.2 := by rw [hs]
    simp only [Cost.add_get, ih, Nat.add_zero, hc]
    cases i with
    | basic b => cases b <;> first | rfl | cases hi
    | bz => rfl
    | jmp => rfl

/-- Store-freedom checker: acceptance proves the program performs zero stores
on every run, so its cost signature may omit `store`. -/
def storeChecker : Checker Stmt (fun s => ∀ st st' c, Eval s st st' c → c.get .store = 0) where
  check := storeFree
  sound s hs st st' c h := by
    induction h with
    | basic => cases ‹Basic› <;> first | rfl | cases hs
    | seq _ _ ih1 ih2 =>
      simp only [storeFree, Bool.and_eq_true] at hs
      simp only [Cost.add_get, ih1 hs.1, ih2 hs.2]
    | ifz_z _ _ ih =>
      simp only [storeFree, Bool.and_eq_true] at hs
      simp only [Cost.add_get, ih hs.1]; rfl
    | ifz_nz _ _ ih =>
      simp only [storeFree, Bool.and_eq_true] at hs
      simp only [Cost.add_get, ih hs.2]; rfl
    | w_z => rfl
    | w_nz _ _ _ ih1 ih2 =>
      simp only [Cost.add_get, ih1 hs, ih2 hs]; rfl
    | asm h => exact steps_noStore hs h

/-! ## Certified rewrites -/

/-- A sound optimization: every run of the result is a run of the original with
the same final state and no more cost. -/
def Refines (s' s : Stmt) : Prop :=
  ∀ st st' c', Eval s' st st' c' → ∃ c, Eval s st st' c ∧ c' ≤ c

theorem Refines.refl (s : Stmt) : Refines s s := fun _ _ c h => ⟨c, h, Cost.le_refl _⟩

theorem Refines.trans {a b c : Stmt} (h1 : Refines a b) (h2 : Refines b c) : Refines a c :=
  fun st st' x h => by
    obtain ⟨y, hy, hxy⟩ := h1 st st' x h
    obtain ⟨z, hz, hyz⟩ := h2 st st' y hy
    exact ⟨z, hz, Cost.le_trans hxy hyz⟩

/-- Rewrites are sound in any sequential context. -/
theorem Refines.seq {s s' t t' : Stmt} (hs : Refines s' s) (ht : Refines t' t) :
    Refines (.seq s' t') (.seq s t) := fun st st' c h => by
  cases h with
  | seq h1 h2 =>
    obtain ⟨c1, e1, l1⟩ := hs _ _ _ h1
    obtain ⟨c2, e2, l2⟩ := ht _ _ _ h2
    exact ⟨_, .seq e1 e2, Cost.add_le_add l1 l2⟩

theorem upd_upd (f : Nat → Nat) (k v w : Nat) : upd (upd f k v) k w = upd f k w := by
  funext j; simp only [upd]; split <;> rfl

/-- **Dead-store elimination** on registers: `li rd n; li rd m` becomes `li rd m`,
same final state, one instruction cheaper. -/
theorem dse (rd n m : Nat) :
    Refines (.basic (.li rd m)) (.seq (.basic (.li rd n)) (.basic (.li rd m))) := by
  intro st st' c h
  cases h
  have e : execB (.li rd m) (execB (.li rd n) st) = execB (.li rd m) st := by
    simp only [execB, upd_upd]
  refine ⟨_, e ▸ Eval.seq Eval.basic Eval.basic, ?_⟩
  intro r; cases r <;> simp [bcost, mk]

end FormLang.Isa
