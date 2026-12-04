import FormLang.Stack
import FormLang.Diff

/-!
# Interface boundaries and the compiler: no hidden cost, all the way down

Boundary glue (calls, returns, argument moves, privilege switches) is ordinary
lower-layer code with explicit cost. A layer is compiled with `entry` and `exit`
glue around each operation.

* `Iface.priced`: the model a caller sees, each operation charged its declared
  crossing price.
* `Impl.withGlue`: a layer plus glue is an exact implementation of the priced
  model. The glue's real cost *is* the declared price, so a crossing cost that
  isn't declared cannot type-check.
* `fused_exact`: a fused boundary (no glue) has price zero: compiled cost is
  exactly the upper model's cost, with no boundary term.
* `fused_le_called`: inlining a boundary is never worse than calling through it,
  so merged layers may cost less than the sum, never more.
* `Pass`, `Pipeline`, `shipped_spec`: every compiler pass carries a proof that it
  preserves behaviour and adds no cost on any resource. End to end, the shipped
  program on the machine behaves as the source says and costs at most the stated
  cost; with exact passes, exactly the stated cost.
* Example: a machine with explicit `call`/`ret` instructions. A called boundary
  is priced exactly 2 cycles per operation; the fused one is free.
-/

namespace FormLang
variable {R : Type}

theorem Cost.add_comm (a b : Cost R) : a + b = b + a :=
  Cost.ext (funext fun _ => Nat.add_comm _ _)

/-- The upper model with a declared crossing price per operation. -/
def Iface.priced (I : Iface R) (price : I.Op → Cost R) : Iface R where
  Op := I.Op
  St := I.St
  step o s := ((I.step o s).1, (I.step o s).2 + price o)

theorem Iface.priced_zero_step (I : Iface R) :
    (I.priced (fun _ => 0)).step = I.step := by
  funext o s; show ((I.step o s).1, (I.step o s).2 + 0) = I.step o s; rw [Cost.add_zero]

/-- Price zero is the unpriced model, on every program. -/
theorem Iface.cost_priced_zero (I : Iface R) (P : Prog I.Op I.St) (s : I.St) :
    cost (I.priced (fun _ => 0)) P s = cost I P s := by
  exact congrArg (fun st => (exec st P s).2) I.priced_zero_step

theorem Iface.cost_priced_of_zero (I : Iface R) {price : I.Op → Cost R} (h : ∀ o, price o = 0)
    (P : Prog I.Op I.St) (s : I.St) : cost (I.priced price) P s = cost I P s := by
  have hs : (I.priced price).step = I.step := by
    funext (o : I.Op) (s : I.St)
    show ((I.step o s).1, (I.step o s).2 + price o) = I.step o s; rw [h o, Cost.add_zero]
  exact congrArg (fun st => (exec st P s).2) hs

/-- Prices only add: same behaviour, no less cost. -/
theorem Iface.priced_improves (I : Iface R) (price : I.Op → Cost R) :
    Improves (Op := I.Op) (St := I.St) I.step (I.priced price).step :=
  fun o s => ⟨rfl, fun r => by show _ ≤ _ + _; omega⟩

namespace Impl
variable {I L : Iface R}

/-- Glue that leaves the abstract state alone and costs exactly `g`. -/
def Glue (A : Impl I L) (p : Prog L.Op L.St) (g : Cost R) : Prop :=
  ∀ t, A.abs (post L p t) = A.abs t ∧ cost L p t = g

/-- **Boundaries are priced exactly.** A layer with entry/exit glue is an exact
implementation of the model charged the glue's cost. -/
def withGlue (A : Impl I L) (entry exit : Prog L.Op L.St) (gIn gOut : Cost R)
    (hin : A.Glue entry gIn) (hout : A.Glue exit gOut) :
    Impl (I.priced fun _ => gIn + gOut) L where
  abs := A.abs
  code o := .seq entry (.seq (A.code o) exit)
  exact o t := by
    have e := hin t
    have b := A.exact o (post L entry t)
    have x := hout (post L (A.code o) (post L entry t))
    refine ⟨?_, ?_⟩
    · show A.abs (post L exit (post L (A.code o) (post L entry t))) = (I.step o (A.abs t)).1
      rw [x.1]; exact b.1.trans (congrArg (fun u => (I.step o u).1) e.1)
    · show cost L entry t + (cost L (A.code o) (post L entry t) +
          cost L exit (post L (A.code o) (post L entry t))) = (I.step o (A.abs t)).2 + (gIn + gOut)
      rw [e.2, x.2]
      have : cost L (A.code o) (post L entry t) = (I.step o (A.abs t)).2 :=
        b.2.trans (congrArg (fun u => (I.step o u).2) e.1)
      rw [this]
      exact Cost.ext (funext fun _ => by simp only [Cost.add_get]; omega)

theorem skip_glue (A : Impl I L) : A.Glue .skip 0 := fun _ => ⟨rfl, rfl⟩

/-- **Fused boundaries are free.** With no glue, the compiled program costs
exactly the upper model's cost: no boundary term at all. -/
theorem fused_exact (A : Impl I L) (P : Prog I.Op I.St) (t : L.St) :
    cost L ((A.withGlue .skip .skip 0 0 A.skip_glue A.skip_glue).compile P) t =
      cost I P (A.abs t) := by
  refine (Impl.cost_compile (A.withGlue .skip .skip 0 0 A.skip_glue A.skip_glue) P t).trans ?_
  exact I.cost_priced_of_zero (fun _ => Cost.add_zero 0) P _

/-- **Crossings cost exactly what they declare**: compiled cost equals the
priced model's cost, and that is never below the unpriced cost. -/
theorem crossing_exact (A : Impl I L) {entry exit : Prog L.Op L.St} {gIn gOut : Cost R}
    (hin : A.Glue entry gIn) (hout : A.Glue exit gOut) (P : Prog I.Op I.St) (t : L.St) :
    cost L ((A.withGlue entry exit gIn gOut hin hout).compile P) t =
      cost (I.priced fun _ => gIn + gOut) P (A.abs t) :=
  Impl.cost_compile (A.withGlue entry exit gIn gOut hin hout) P t

/-- **Merging is never worse.** Inlining the boundary (plain `compile`) has the
same behaviour and no more cost than calling through glue. -/
theorem fused_le_called (A : Impl I L) {entry exit : Prog L.Op L.St} {gIn gOut : Cost R}
    (hin : A.Glue entry gIn) (hout : A.Glue exit gOut) (P : Prog I.Op I.St) (t : L.St) :
    A.abs (post L (A.compile P) t) =
      A.abs (post L ((A.withGlue entry exit gIn gOut hin hout).compile P) t) ∧
    cost L (A.compile P) t ≤ cost L ((A.withGlue entry exit gIn gOut hin hout).compile P) t := by
  have h := exec_mono (I.priced_improves fun _ => gIn + gOut) P (A.abs t)
  refine ⟨?_, ?_⟩
  · rw [A.post_compile]
    exact h.1.trans (Impl.post_compile (A.withGlue entry exit gIn gOut hin hout) P t).symm
  · rw [A.cost_compile, crossing_exact]; exact h.2

end Impl

/-! ## The compiler: every pass proven no worse -/

/-- A compiler pass over a fixed machine: preserves behaviour, adds no cost. -/
structure Pass {Op St : Type} (step : Op → St → St × Cost R) where
  run : Prog Op St → Prog Op St
  sound : ∀ P s, (exec step (run P) s).1 = (exec step P s).1 ∧
    (exec step (run P) s).2 ≤ (exec step P s).2

def Pipeline {Op St : Type} {step : Op → St → St × Cost R} : List (Pass step) → Prog Op St → Prog Op St
  | [] => id
  | p :: ps => fun P => Pipeline ps (p.run P)

theorem Pipeline.sound {Op St : Type} {step : Op → St → St × Cost R} :
    ∀ (ps : List (Pass step)) P s, (exec step (Pipeline ps P) s).1 = (exec step P s).1 ∧
      (exec step (Pipeline ps P) s).2 ≤ (exec step P s).2
  | [], _, _ => ⟨rfl, Cost.le_refl _⟩
  | p :: ps, P, s => by
    obtain ⟨a1, a2⟩ := Pipeline.sound ps (p.run P) s
    obtain ⟨b1, b2⟩ := p.sound P s
    exact ⟨a1.trans b1, Cost.le_trans a2 b2⟩

/-- **No hidden cost, end to end.** Lower through any tower of layers to the
machine, run any proven pipeline: the shipped program does what the source
says and costs at most the stated source cost, on every resource, from every
machine state. -/
theorem shipped_spec {I M : Iface R} (T : Tower I M) (ps : List (Pass M.step))
    (P : Prog I.Op I.St) (t : M.St) :
    T.flatten.abs (post M (Pipeline ps (T.flatten.compile P)) t) = post I P (T.flatten.abs t) ∧
    cost M (Pipeline ps (T.flatten.compile P)) t ≤ cost I P (T.flatten.abs t) := by
  obtain ⟨h1, h2⟩ := Pipeline.sound ps (T.flatten.compile P) t
  refine ⟨?_, ?_⟩
  · show T.flatten.abs (exec M.step _ t).1 = _
    rw [h1]; exact T.flatten.post_compile P t
  · rw [← T.flatten.cost_compile P t]; exact h2

/-- Exact passes (cost preserved, not just bounded) give exactly the stated cost. -/
theorem shipped_exact {I M : Iface R} (T : Tower I M) (ps : List (Pass M.step))
    (hex : ∀ p ∈ ps, ∀ P s, (exec M.step (p.run P) s).2 = (exec M.step P s).2)
    (P : Prog I.Op I.St) (t : M.St) :
    cost M (Pipeline ps (T.flatten.compile P)) t = cost I P (T.flatten.abs t) := by
  rw [← T.flatten.cost_compile P t]
  show (exec M.step (Pipeline ps _) t).2 = (exec M.step _ t).2
  generalize T.flatten.compile P = Q
  induction ps generalizing Q with
  | nil => rfl
  | cons p ps ih =>
    show (exec M.step (Pipeline ps (p.run Q)) t).2 = _
    rw [ih (fun p' hp' => hex p' (List.mem_cons_of_mem _ hp')) (p.run Q)]
    exact hex p (List.mem_cons_self ..) Q t

/-- Optimal at the top stays optimal after compilation: a no-worse pipeline
cannot raise cost above the optimal source cost. -/
theorem shipped_optimal {I M : Iface R} (T : Tower I M) (ps : List (Pass M.step))
    {spec : I.St → I.St → Prop} {P : Prog I.Op I.St} (hP : Optimal I spec P) :
    Optimal M (T.flatten.pull spec) (Pipeline ps (T.flatten.compile P)) := by
  have hopt := T.optimal_on_machine hP
  refine ⟨fun t => ?_, fun Q hQ t => ?_⟩
  · show spec _ _
    rw [show post M (Pipeline ps (T.flatten.compile P)) t = post M (T.flatten.compile P) t from
      (Pipeline.sound ps _ t).1]
    exact hopt.1 t
  · exact Cost.le_trans (Pipeline.sound ps _ t).2 (hopt.2 Q hQ t)

/-! ## Example: explicit call/return glue on a machine -/

namespace GlueEx

inductive Res | cycle deriving DecidableEq
inductive MOp | work | call | ret

def one : Cost Res := ⟨fun _ => 1⟩

/-- Machine: `work` advances state, `call`/`ret` are pure glue costing one cycle. -/
abbrev Mach : Iface Res where
  Op := MOp
  St := Nat
  step
    | .work, s => (s + 1, one)
    | .call, s => (s, one)
    | .ret, s => (s, one)

/-- Upper model: a single `work` operation. -/
abbrev Up : Iface Res where
  Op := Unit
  St := Nat
  step _ s := (s + 1, one)

def impl : Impl Up Mach where
  abs s := s
  code _ := .op .work
  exact _ _ := ⟨rfl, rfl⟩

theorem call_glue : impl.Glue (.op .call) one := fun _ => ⟨rfl, rfl⟩
theorem ret_glue : impl.Glue (.op .ret) one := fun _ => ⟨rfl, rfl⟩

/-- Called boundary: every operation pays exactly `call + ret`. -/
def called := impl.withGlue (.op .call) (.op .ret) one one call_glue ret_glue

/-- One call through the boundary costs exactly 3 cycles (1 work + 2 glue). -/
example : (cost Mach (called.compile (.op ())) 0).get .cycle = 3 := rfl
/-- Fused, the same operation costs exactly 1 cycle. -/
example : (cost Mach (impl.compile (.op ())) 0).get .cycle = 1 := rfl
/-- Ten fused operations: exactly 10 cycles; ten called: exactly 30. -/
example : (cost Mach (impl.compile (.rep 10 (.op ()))) 0).get .cycle = 10 := rfl
example : (cost Mach (called.compile (.rep 10 (.op ()))) 0).get .cycle = 30 := rfl

end GlueEx
end FormLang
