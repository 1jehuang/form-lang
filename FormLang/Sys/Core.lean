import FormLang.Sys.Exec

/-!
# `Sys`: the Lean-native systems language

Staging: **Lean runs at compile time, only `Stmt` runs on the machine.**

* `Exp` is a runtime machine word (it lives in a register). Plain Lean values
  (`Nat`, lists, functions) exist only at compile time and cost nothing at run
  time: a Lean `for` over a `Nat` unrolls.
* `Sys α` is a code generator: it allocates registers and emits `Stmt`.
  `Sys.gen` returns the program. There is no extra trusted translation: the
  meaning of a `Sys` program *is* `Eval` of the `Stmt` it emits, and
  `compile_correct` carries that, cost included, to the ISA.
* No hidden cost: every operation emits exactly the instructions listed in
  its doc comment. No GC, no closures at run time, no implicit allocation.
-/

set_option linter.deprecated false

namespace FormLang.Sys
open Isa

/-- A runtime word, held in a machine register. -/
structure Exp where
  reg : Nat
deriving Repr, DecidableEq, Inhabited

structure Gen where
  next : Nat
  code : Stmt

abbrev Sys := StateM Gen

/-- Append a statement (the empty program is absorbed, so no `skip` noise). -/
def emit (s : Stmt) : Sys Unit := modify fun g =>
  { g with code := match g.code with | .asm [] => s | c => .seq c s }

/-- A fresh register (compile time only, emits nothing). -/
def fresh : Sys Exp := modifyGet fun g => (⟨g.next⟩, { g with next := g.next + 1 })

/-- Generate code for a nested block without emitting it. -/
def block (m : Sys α) : Sys (α × Stmt) := do
  let g ← get
  set { g with code := Stmt.skip }
  let a ← m
  let g' ← get
  set { g' with code := g.code }
  return (a, g'.code)

/-- Run the generator. Registers below `base` are reserved for arguments. -/
def gen (m : Sys α) (base : Nat := 16) : Stmt := (m.run ⟨base, .asm []⟩).2.code

/-- Argument `i` (by calling convention, register `i`). -/
def arg (i : Nat) : Exp := ⟨i⟩

/-! ## Operations (each emits exactly one instruction unless noted) -/

/-- `li`: a constant. -/
def imm (n : Nat) : Sys Exp := do let x ← fresh; emit (.basic (.li x.reg n)); return x
def add (a b : Exp) : Sys Exp := do let x ← fresh; emit (.basic (.add x.reg a.reg b.reg)); return x
def sub (a b : Exp) : Sys Exp := do let x ← fresh; emit (.basic (.sub x.reg a.reg b.reg)); return x
/-- `ld`: one load. -/
def load (p : Exp) : Sys Exp := do let x ← fresh; emit (.basic (.ld x.reg p.reg)); return x
/-- `st`: one store. -/
def store (p v : Exp) : Sys Unit := emit (.basic (.st p.reg v.reg))
/-- Fence: one flush, no data effect. -/
def fence : Sys Unit := emit (.basic .fence)

/-- In-place updates of a mutable variable. -/
def setAdd (x a b : Exp) : Sys Unit := emit (.basic (.add x.reg a.reg b.reg))
def setSub (x a b : Exp) : Sys Unit := emit (.basic (.sub x.reg a.reg b.reg))
def setImm (x : Exp) (n : Nat) : Sys Unit := emit (.basic (.li x.reg n))

/-- A mutable variable initialised to a constant (one `li`). -/
def var (n : Nat) : Sys Exp := imm n

/-- A mutable copy of `e`: `li t 0; add x e t` (two instructions). -/
def copy (e : Exp) : Sys Exp := do let z ← imm 0; add e z

/-! ## Control flow (costs exactly as in `Eval`: one branch per decision,
one jump per taken back edge / else exit) -/

/-- Run `t` if `c = 0`, else `e`. -/
def ifZero (c : Exp) (t e : Sys Unit) : Sys Unit := do
  let (_, st) ← block t
  let (_, se) ← block e
  emit (.ifz c.reg st se)

/-- `while c ≠ 0 do body`. -/
def whileNz (c : Exp) (body : Sys Unit) : Sys Unit := do
  let (_, sb) ← block body
  emit (.whilenz c.reg sb)

/-- Compile-time loop: emits `body 0; ...; body (n-1)` with no runtime loop
(structural, so the kernel evaluates it quickly). -/
def unroll : Nat → (Nat → Sys Unit) → Sys Unit
  | 0, _ => pure ()
  | n + 1, body => do unroll n body; body n

/-- Inline machine code. Carries ISA semantics, so it is proven, not trusted. -/
def asm (D : List Instr) : Sys Unit := emit (.asm D)

/-! ## Notation -/

scoped infixl:65 " +ₑ " => add
scoped infixl:65 " -ₑ " => sub

/-! ## Running and costing -/

/-- Exact cost of a straight-line `Sys` program (state independent). -/
def costOf (m : Sys α) : Cost Res := scost (gen m)

/-- Run on concrete inputs with the sound interpreter. -/
def run (m : Sys α) (st : MSt) (fuel : Nat := 100000) : Option (MSt × Cost Res) :=
  exec fuel (gen m) st

/-- Show a cost vector. -/
def showCost (c : Cost Res) : String :=
  s!"instr={c.get .instr} load={c.get .load} store={c.get .store} branch={c.get .branch} flush={c.get .flush}"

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

/-- **The `Sys` → ISA theorem.** Any source run of a `Sys` program is an ISA
run of its compiled image with the same final state and exactly the same cost. -/
theorem sys_correct (m : Sys α) {st st' : MSt} {c : Cost Res} (h : Eval (gen m) st st' c) :
    Steps (compile (gen m)) 0 st (compile (gen m)).length st' c := compile_run h

/-- Straight-line `Sys` code: runs from every state, at exactly `costOf m` on the ISA. -/
theorem sys_straight (m : Sys α) (hs : Straight (gen m) = true) (st : MSt) :
    Steps (compile (gen m)) 0 st (compile (gen m)).length (srun (gen m) st) (costOf m) :=
  compile_run (straight_eval _ hs st)

end FormLang.Sys

/-- `simp_cost`: close `costOf m = c` / straight-line goals by computation. -/
macro "simp_cost" : tactic => `(tactic| (apply FormLang.Sys.cost_ext <;> rfl))
