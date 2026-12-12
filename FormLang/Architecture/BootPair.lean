import FormLang.Architecture.Concurrent
import FormLang.Architecture.BootDispatch
import FormLang.Sys.KBootPages

/-! Supervisor call boundary for the fixed two-job ELF. The ABI setup, choice of
live caller, and retirement decision are inputs, not conclusions about boot.S.
A foreign call may update the shared result, but must stutter on our live token. -/
namespace FormLang.Architecture.BootPair
open Isa Sys BootDispatch Concurrent

def token (i : Bool) : Nat := if i then 0x113000 else 0x109000
def slot (i : Bool) := token i / 8
def result := 0x101130 / 8

theorem distinct (i : Bool) : slot (!i) ≠ slot i := by cases i <;> decide
theorem outside (i : Bool) : slot i ≠ result := by cases i <;> decide

def resume (i keep : Bool) := if keep then token i else 0

def abi (s : MSt) (i keep : Bool) :=
  s.regs 0 = slot i ∧ s.regs 1 = slot (!i) ∧ s.regs 2 = resume i keep ∧ s.regs 3 = result

def Live (s : MSt) (i : Bool) := s.mem (slot i) = token i

def localSpec (i : Bool) : Spec MSt Bool where
  init s := Live s i
  safe s := Live s i ∨ s.mem (slot i) = 0
  enabled s keep := Live s i ∧ abi s i keep
  next s keep t c := t.mem (slot i) = resume i keep ∧
    t.mem (slot (!i)) = s.mem (slot (!i)) ∧
    t.mem result = pick (resume i keep) (s.mem (slot (!i))) ∧
    (∀ j, j ≠ slot i → j ≠ result → t.mem j = s.mem j) ∧
    c = price selected (decide (s.mem (slot (!i)) = 0))
  initial _ h := .inl h
  preserve _ keep _ _ _ _ hn := by cases keep; exact .inr hn.1; exact .inl hn.1

theorem post {s t : MSt} {i keep : Bool} (args : abi s i keep) (h : footprint s t) :
    (localSpec i).next s keep t (price selected (decide (s.mem (slot (!i)) = 0))) := by
  obtain ⟨a,b,c,d⟩ := args
  unfold footprint at h
  rw [a,b,c,d] at h
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp [h, upd, outside]
  · simp [h, upd, outside, distinct]
  · simp [h, upd]
  · intro j hj hr; simp [h, upd, hj, hr]

def system (i : Bool) : Component MSt Bool where
  spec := localSpec i
  view := id
  rely s t := t.mem (slot i) = s.mem (slot i)
  stable s t hs h := by change Live t i ∨ _; unfold Live; rw [h]; exact hs
  impl := {
    program := fun _ => dispatch
    checked := by
      intro s keep _ he
      have args : abi s i keep := he.2
      have sep : separated s := by unfold separated; rw [args.1,args.2.1]; exact distinct i
      let empty := decide (s.mem (slot (!i)) = 0)
      have ha : spec.enabled s empty := by simp [spec, empty, args.2.1]
      obtain ⟨t, ev⟩ := family.exactCost selected s empty sep ha
      have run := sys_correct _ ev
      have hn := (family.build selected).checked.refines sep ha run
      exact ⟨t, _, ev, post args hn.1.1⟩ }

theorem compatible : Compatible system := by
  intro s e t c hs he run j hj
  have h := (system e.1).impl.checked.refines (hs e.1) he run
  have eq : j = !e.1 := by cases j <;> cases heq : e.1 <;> simp_all
  subst j
  exact h.1.2.1

def linked := link system compatible

/-- A job may retire once. No transition of the other job can resurrect it. -/
def lifecycle : Spec Nat Bool where
  init x := x ≠ 0
  safe _ := True
  enabled x _ := x ≠ 0
  next x keep y _ := y = if keep then x else 0
  initial _ _ := trivial
  preserve _ _ _ _ _ _ _ := trivial

def tenant (i : Bool) : Observer system Nat Bool where
  spec := lifecycle
  view s := s.mem (slot i)
  label e := if i = e.1 then some e.2 else none
  initial s hs := by
    have h : Live s i := hs i
    change s.mem (slot i) ≠ 0
    rw [h]; cases i <;> decide
  simulate s e t c _ he hn := by
    by_cases eq : i = e.1
    · simp only [eq, ↓reduceIte]; subst i
      have live : Live s e.1 := he.1
      refine ⟨?_, ?_⟩
      · change s.mem (slot e.1) ≠ 0; rw [live]; cases e.1 <;> decide
      · change t.mem (slot e.1) = if e.2 then s.mem (slot e.1) else 0
        rw [live]; exact hn.1.1
    · simp only [eq, ↓reduceIte]; exact hn.2 i eq

/-- Registers, inputs, and unrelated memory may change between calls. Only the
owner's slot needs protection. Finite prefixes include the final retirement. -/
theorem no_resurrection (i : Bool) (x : Trace MSt) (events : Nat → Bool × Bool)
    {n m : Nat} (le : n ≤ m) (dead : (x n).mem (slot i) = 0)
    (step : ∀ k, n ≤ k → k < m → ∃ t c, Enabled system (x k) (events k) ∧
      Step system (x k) (events k) t c ∧ (x (k+1)).mem (slot i) = t.mem (slot i)) :
    (x m).mem (slot i) = 0 := by
  induction le with
  | refl => exact dead
  | @step k hk ih =>
    have prev := ih fun j hj lt => step j hj (Nat.lt_succ_of_lt lt)
    obtain ⟨t, _, he, run, eq⟩ := step k hk (Nat.lt_succ_self k)
    have safe : (localSpec (events k).1).safe (x k) := .inl he.1
    have hn := ((system (events k).1).impl.checked.refines safe he run).1
    have foreign : i ≠ (events k).1 := by
      intro a
      have h : Live (x k) (events k).1 := he.1
      rw [← a] at h
      have nz : token i ≠ 0 := by cases i <;> decide
      exact nz (h.symm.trans prev)
    have neq : slot i ≠ slot (events k).1 := by
      generalize (events k).1 = j at foreign ⊢
      cases i <;> cases j <;> first | contradiction | decide
    exact eq.trans ((hn.2.2.2.1 (slot i) neq (outside i)).trans prev)

/-- Dispatch stops iff neither slot is live. In particular it cannot choose
an unknown token from a safe state. -/
theorem decision {s t : MSt} {e : Bool × Bool} {c : Cost Res}
    (hs : Safe system s) (he : Enabled system s e) (run : Step system s e t c) :
    (t.mem result = 0 ↔ ∀ j, t.mem (slot j) = 0) ∧
    (t.mem result ≠ 0 → ∃ j, Live t j ∧ t.mem result = token j) := by
  have hn := ((system e.1).impl.checked.refines (hs e.1) he run).1
  have cur : t.mem (slot e.1) = resume e.1 e.2 := hn.1
  have peer : t.mem (slot (!e.1)) = s.mem (slot (!e.1)) := hn.2.1
  have out : t.mem result = pick (resume e.1 e.2) (s.mem (slot (!e.1))) := hn.2.2.1
  have sel : t.mem result = pick (t.mem (slot e.1)) (t.mem (slot (!e.1))) := by rw [peer,cur,out]
  have safe := (linked.checked.refines hs he run).2
  have live : ∀ j, t.mem (slot j) ≠ 0 → Live t j := fun j h =>
    Or.resolve_right (show Live t j ∨ t.mem (slot j) = 0 from safe j) h
  rw [sel]; unfold pick
  by_cases empty : t.mem (slot (!e.1)) = 0
  · rw [ite_eq_left empty]
    refine ⟨⟨fun hz j => ?_, fun h => h _⟩, fun h => ⟨e.1, live _ h, live _ h⟩⟩
    cases j <;> cases h : e.1 <;> simp_all
  · rw [ite_eq_right empty]
    exact ⟨⟨fun h => False.elim (empty h), fun h => h _⟩, fun h => ⟨_, live _ h, live _ h⟩⟩

/-- Read the token and peer pointer from the same snapshot as the page check. -/
def initialWord (b : ByteArray) (j : Nat) := KBootPages.le b (8192 + (8*j - 0x101000)) 8

def check (b : ByteArray) : Bool := [false,true].all fun i =>
  initialWord b (slot i) == token i && initialWord b (slot i + 2) == token (!i)

theorem initialized {b : ByteArray} (h : check b = true) (regs : Nat → Nat) :
    Init system ⟨regs, initialWord b⟩ ∧ ∀ i, initialWord b (slot i + 2) = token (!i) := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun i => (h i (by cases i <;> simp)).1, fun i => (h i (by cases i <;> simp)).2⟩
end FormLang.Architecture.BootPair
