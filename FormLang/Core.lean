import FormLang.Cost

/-!
# Core calculus with an exact, state-threaded cost semantics

An *interface* (a layer, as seen by its callers) is a set of operations over an
abstract state. Each operation is a state transformer that also returns the
exact resource vector it consumes:

  `step : Op → St → St × Cost R`

This is the cost model from the design: cost depends on the input *and* on the
starting state, and the next state is returned so that calls compose exactly.

Programs over an interface are structured: primitive operations, sequencing,
state-dependent branches, and counted repetition. Control flow itself is free in
this core; a layer that wants branches to cost something exposes that cost
through its operations.
-/

namespace FormLang

variable {R : Type}

/-- A layer's interface: operations, abstract state, and the exact cost model. -/
structure Iface (R : Type) where
  Op : Type
  St : Type
  step : Op → St → St × Cost R

/-- Programs over operations `Op`, with branch conditions on state `St`. -/
inductive Prog (Op St : Type) where
  | op   : Op → Prog Op St
  | skip : Prog Op St
  | seq  : Prog Op St → Prog Op St → Prog Op St
  | ite  : (St → Bool) → Prog Op St → Prog Op St → Prog Op St
  | rep  : Nat → Prog Op St → Prog Op St

variable {Op St : Type}

/-- Sequential composition of cost-carrying state transformers: states thread
through, costs add. -/
def seqC (f g : St → St × Cost R) (s : St) : St × Cost R :=
  ((g (f s).1).1, (f s).2 + (g (f s).1).2)

def iterC (f : St → St × Cost R) : Nat → St → St × Cost R
  | 0, s => (s, 0)
  | n + 1, s => seqC f (iterC f n) s

/-- The semantics: final state and exact cost. -/
def exec (step : Op → St → St × Cost R) : Prog Op St → St → St × Cost R
  | .op o, s => step o s
  | .skip, s => (s, 0)
  | .seq p q, s => seqC (exec step p) (exec step q) s
  | .ite c p q, s => if c s then exec step p s else exec step q s
  | .rep n p, s => iterC (exec step p) n s

theorem exec_seq (step : Op → St → St × Cost R) (p q : Prog Op St) :
    exec step (.seq p q) = seqC (exec step p) (exec step q) := rfl
theorem exec_rep (step : Op → St → St × Cost R) (n : Nat) (p : Prog Op St) :
    exec step (.rep n p) = iterC (exec step p) n := rfl

/-- The exact cost of a program over an interface, as a function of its start state. -/
def cost (I : Iface R) (P : Prog I.Op I.St) (s : I.St) : Cost R := (exec I.step P s).2
def post (I : Iface R) (P : Prog I.Op I.St) (s : I.St) : I.St := (exec I.step P s).1

/-! ## Exact composition

Costs compose by threading state, with no slack: the cost of `p; q` is exactly
the cost of `p` plus the cost of `q` *from the state `p` leaves behind*. -/

theorem cost_seq (I : Iface R) (p q : Prog I.Op I.St) (s : I.St) :
    cost I (.seq p q) s = cost I p s + cost I q (post I p s) := rfl

theorem post_seq (I : Iface R) (p q : Prog I.Op I.St) (s : I.St) :
    post I (.seq p q) s = post I q (post I p s) := rfl

theorem cost_skip (I : Iface R) (s : I.St) : cost I .skip s = 0 := rfl

theorem cost_rep_succ (I : Iface R) (n : Nat) (p : Prog I.Op I.St) (s : I.St) :
    cost I (.rep (n + 1) p) s = cost I p s + cost I (.rep n p) (post I p s) := rfl

end FormLang
