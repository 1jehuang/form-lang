import FormLang.Compiler

/-!
# Executable semantics for `Stmt`, and exact-cost proof rules

* `exec`: a fuel-bounded interpreter returning final state and exact cost.
  `exec_sound`: whatever it returns is a real `Eval` derivation, so (by
  `compile_correct`) it is also exactly what the ISA does.
* `Straight`: loop-free code. `straight_eval`: such code always runs, and its
  cost `scost` is a closed function of the code alone (independent of state).
  This is what `simp_cost` uses.
* `while_exact`: loop rule with an invariant indexed by remaining iterations;
  cost is exactly `n • (brC + body + brC) + brC`.
-/

set_option linter.deprecated false

namespace FormLang.Isa

/-- `n` copies of a cost vector. -/
def nsm : Nat → Cost Res → Cost Res
  | 0, _ => 0
  | n + 1, c => c + nsm n c

@[simp] theorem nsm_get (n : Nat) (c : Cost Res) (r : Res) : (nsm n c).get r = n * c.get r := by
  induction n with
  | zero => simp [nsm]
  | succ n ih => simp [nsm, ih, Nat.succ_mul, Nat.add_comm]

/-- The empty statement. -/
abbrev Stmt.skip : Stmt := .asm []

theorem eval_skip (st : MSt) : Eval Stmt.skip st st 0 := .asm .refl

/-- Fuel-bounded interpreter. Each recursive call consumes one unit of fuel. -/
def exec : Nat → Stmt → MSt → Option (MSt × Cost Res)
  | 0, _, _ => none
  | _ + 1, .basic b, st => some (execB b st, bcost b)
  | f + 1, .seq s t, st =>
    (exec f s st).bind fun (st1, c1) => (exec f t st1).map fun (st2, c2) => (st2, c1 + c2)
  | f + 1, .ifz r s t, st =>
    if st.regs r = 0 then (exec f s st).map fun (st', c) => (st', brC + c)
    else (exec f t st).map fun (st', c) => (st', brC + c + brC)
  | f + 1, .whilenz r s, st =>
    if st.regs r = 0 then some (st, brC)
    else (exec f s st).bind fun (st1, c1) =>
      (exec f (.whilenz r s) st1).map fun (st2, c2) => (st2, brC + c1 + brC + c2)
  | _ + 1, .asm [], st => some (st, 0)
  | _ + 1, .asm (_ :: _), _ => none

/-- **Interpreter soundness**: every interpreter result is a source derivation,
hence (via `compile_correct`) the exact ISA behaviour and cost. -/
theorem exec_sound : ∀ (f : Nat) (s : Stmt) (st st' : MSt) (c : Cost Res),
    exec f s st = some (st', c) → Eval s st st' c := by
  intro f
  induction f with
  | zero => intro s st st' c h; simp [exec] at h
  | succ f ih =>
    intro s st st' c h
    cases s with
    | basic b => simp [exec] at h; obtain ⟨rfl, rfl⟩ := h; exact .basic
    | seq s t =>
      simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨st1, c1⟩, h1, ⟨st2, c2⟩, h2, he⟩ := h
      cases he; exact .seq (ih _ _ _ _ h1) (ih _ _ _ _ h2)
    | ifz r s t =>
      simp only [exec] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨a, b⟩, h1, he⟩ := h; cases he; exact .ifz_z ‹_› (ih _ _ _ _ h1)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨a, b⟩, h1, he⟩ := h; cases he; exact .ifz_nz ‹_› (ih _ _ _ _ h1)
    | whilenz r s =>
      simp only [exec] at h
      split at h
      · cases h; exact .w_z ‹_›
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨⟨st1, c1⟩, h1, ⟨st2, c2⟩, h2, he⟩ := h
        cases he; exact .w_nz ‹_› (ih _ _ _ _ h1) (ih _ _ _ _ h2)
    | asm D =>
      cases D with
      | nil => simp [exec] at h; obtain ⟨rfl, rfl⟩ := h; exact .asm .refl
      | cons => simp [exec] at h

/-! ## Straight-line code: cost is a closed function of the code -/

/-- Loop-free, branch-free code built from basic instructions. -/
def Straight : Stmt → Bool
  | .basic _ => true
  | .seq s t => Straight s && Straight t
  | .asm [] => true
  | _ => false

def srun : Stmt → MSt → MSt
  | .basic b, st => execB b st
  | .seq s t, st => srun t (srun s st)
  | _, st => st

def scost : Stmt → Cost Res
  | .basic b => bcost b
  | .seq s t => scost s + scost t
  | _ => 0

theorem straight_eval : ∀ (s : Stmt), Straight s = true → ∀ st, Eval s st (srun s st) (scost s)
  | .basic b, _, st => .basic
  | .seq s t, h, st => by
    simp only [Straight, Bool.and_eq_true] at h
    exact .seq (straight_eval s h.1 st) (straight_eval t h.2 _)
  | .asm [], _, st => .asm .refl
  | .asm (_ :: _), h, _ => by simp [Straight] at h
  | .ifz .., h, _ => by simp [Straight] at h
  | .whilenz .., h, _ => by simp [Straight] at h

/-- Exact cost of straight-line code, for every state. -/
theorem straight_cost {s : Stmt} (hs : Straight s = true) {st st' : MSt} {c : Cost Res}
    (h : Eval s st st' c) : c = scost s ∧ st' = srun s st :=
  let ⟨h1, h2⟩ := Eval.det h (straight_eval s hs st); ⟨h2, h1⟩

/-! ## Loops with exact cost -/

/-- **Exact loop rule.** `I k st`: the loop has exactly `k` iterations left.
Each iteration costs exactly `c`; the whole loop costs
`n • (brC + c + brC) + brC`. -/
theorem while_exact {r : Nat} {body : Stmt} {c : Cost Res} (I : Nat → MSt → Prop)
    (h0 : ∀ st, I 0 st → st.regs r = 0)
    (hs : ∀ k st, I (k + 1) st → st.regs r ≠ 0 ∧ ∃ st', Eval body st st' c ∧ I k st') :
    ∀ n st, I n st → ∃ st', Eval (.whilenz r body) st st' (nsm n (brC + c + brC) + brC) ∧ I 0 st' := by
  intro n
  induction n with
  | zero => intro st h; exact ⟨st, by rw [nsm, Cost.zero_add]; exact .w_z (h0 st h), h⟩
  | succ n ih =>
    intro st h
    obtain ⟨hnz, st1, hb, h1⟩ := hs n st h
    obtain ⟨st2, hw, h2⟩ := ih st1 h1
    refine ⟨st2, ?_, h2⟩
    have := Eval.w_nz hnz hb hw
    simpa [nsm, Cost.add_assoc] using this

/-! ## Hoare triples with exact cost

`Triple P s Q`: from any state satisfying `P`, `s` terminates, and the final
state and **exact** cost satisfy `Q`. Total correctness: no divergence. -/

def Triple (P : MSt → Prop) (s : Stmt) (Q : MSt → Cost Res → Prop) : Prop :=
  ∀ st, P st → ∃ st' c, Eval s st st' c ∧ Q st' c

namespace Triple

theorem basic (b : Basic) (Q : MSt → Cost Res → Prop) :
    Triple (fun st => Q (execB b st) (bcost b)) (.basic b) Q :=
  fun st h => ⟨_, _, .basic, h⟩

theorem seq {P : MSt → Prop} {s t : Stmt} {R : MSt → Cost Res → Prop}
    {Q : MSt → Cost Res → Prop}
    (hs : Triple P s R) (ht : ∀ c1, Triple (fun st => R st c1) t (fun st c2 => Q st (c1 + c2))) :
    Triple P (.seq s t) Q := fun st h =>
  let ⟨st1, c1, e1, r1⟩ := hs st h
  let ⟨st2, c2, e2, q⟩ := ht c1 st1 r1
  ⟨st2, c1 + c2, .seq e1 e2, q⟩

theorem ifz {P : MSt → Prop} {r : Nat} {s t : Stmt} {Q : MSt → Cost Res → Prop}
    (hs : Triple (fun st => P st ∧ st.regs r = 0) s (fun st c => Q st (brC + c)))
    (ht : Triple (fun st => P st ∧ st.regs r ≠ 0) t (fun st c => Q st (brC + c + brC))) :
    Triple P (.ifz r s t) Q := fun st h => by
  by_cases hr : st.regs r = 0
  · obtain ⟨st', c, e, q⟩ := hs st ⟨h, hr⟩; exact ⟨st', _, .ifz_z hr e, q⟩
  · obtain ⟨st', c, e, q⟩ := ht st ⟨h, hr⟩; exact ⟨st', _, .ifz_nz hr e, q⟩

theorem conseq {P P' : MSt → Prop} {s : Stmt} {Q Q' : MSt → Cost Res → Prop}
    (hp : ∀ st, P' st → P st) (h : Triple P s Q) (hq : ∀ st c, Q st c → Q' st c) :
    Triple P' s Q' := fun st hp' =>
  let ⟨st', c, e, q⟩ := h st (hp st hp')
  ⟨st', c, e, hq _ _ q⟩

/-- Exact loop rule as a triple. -/
theorem whilenz {r : Nat} {body : Stmt} {c : Cost Res} (I : Nat → MSt → Prop)
    (h0 : ∀ st, I 0 st → st.regs r = 0)
    (hs : ∀ k, Triple (fun st => I (k + 1) st) body (fun st' c' => c' = c ∧ I k st'))
    (hnz : ∀ k st, I (k + 1) st → st.regs r ≠ 0) (n : Nat) :
    Triple (I n) (.whilenz r body) (fun st c' => c' = nsm n (brC + c + brC) + brC ∧ I 0 st) :=
  fun st h =>
    let ⟨st', e, i⟩ := while_exact I h0 (fun k st hi =>
      let ⟨st', c', e, hc, hi'⟩ := hs k st hi
      ⟨hnz k st hi, st', hc ▸ e, hi'⟩) n st h
    ⟨st', _, e, rfl, i⟩

/-- Straight-line code: exact cost is `scost`, final state is `srun`. -/
theorem straight {s : Stmt} (hs : Straight s = true) (Q : MSt → Cost Res → Prop) :
    Triple (fun st => Q (srun s st) (scost s)) s Q :=
  fun st h => ⟨_, _, straight_eval s hs st, h⟩

/-- Triples transfer to the machine: same final state, same exact cost. -/
theorem isa {P : MSt → Prop} {s : Stmt} {Q : MSt → Cost Res → Prop} (h : Triple P s Q)
    (st : MSt) (hp : P st) :
    ∃ st' c, Steps (compile s) 0 st (compile s).length st' c ∧ Q st' c :=
  let ⟨st', c, e, q⟩ := h st hp
  ⟨st', c, compile_run e, q⟩

end Triple

end FormLang.Isa

-- Cost equality belongs to the ISA semantics, independently of any builder.
namespace FormLang.Sys
open Isa

/-- Cost vectors over `Res` are equal iff all five counts are. -/
theorem cost_ext {a b : Cost Res} (h1 : a.get .instr = b.get .instr) (h2 : a.get .load = b.get .load)
    (h3 : a.get .store = b.get .store) (h4 : a.get .branch = b.get .branch)
    (h5 : a.get .flush = b.get .flush) : a = b :=
  Cost.ext (funext fun r => by cases r <;> assumption)

instance : DecidableEq (Cost Res) := fun a b =>
  if h : a.get .instr = b.get .instr ∧ a.get .load = b.get .load ∧ a.get .store = b.get .store ∧
      a.get .branch = b.get .branch ∧ a.get .flush = b.get .flush then
    isTrue (cost_ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else isFalse fun e => h (by subst e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

end FormLang.Sys

/-- `simp_cost`: close straight-line cost equality goals by computation. -/
macro "simp_cost" : tactic => `(tactic| (apply FormLang.Sys.cost_ext <;> rfl))
