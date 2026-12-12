import FormLang.Sys.TsoControl

namespace FormLang.Sys.Tso.Control.Test
open Isa

def poll : List Instr := [.effect (.basic (.ld 1 0)),.branchZero 1 0]
def publish : List Instr := [.effect (.basic (.li 2 1)),.effect (.basic (.st 0 2))]
def zero : Nat → Nat := fun _ => 0

def initial : Machine := ⟨[⟨poll,0,zero,[]⟩,⟨publish,0,zero,[]⟩],zero⟩
def loaded := upd zero 1 0
def writer := upd zero 2 1
def published := upd zero 0 1

def cut : Machine := ⟨[⟨poll,1,loaded,[]⟩,⟨publish,2,writer,[]⟩],published⟩
def back : Machine := ⟨[⟨poll,0,loaded,[]⟩,⟨publish,2,writer,[]⟩],published⟩
def observed := upd loaded 1 1
def final : Machine := ⟨[⟨poll,2,observed,[]⟩,⟨publish,2,writer,[]⟩],published⟩

private theorem left {u v w m n y} (act : Local u m w n) (tail : Run ⟨[w,v],n⟩ y) :
    Run ⟨[u,v],m⟩ y := .step ⟨0,by simp,w,n,act,rfl⟩ tail
private theorem right {u v w m n y} (act : Local v m w n) (tail : Run ⟨[u,w],n⟩ y) :
    Run ⟨[u,v],m⟩ y := .step ⟨1,by simp,w,n,act,rfl⟩ tail

/-- CPU 0 samples zero. CPU 1 then retires its constant/store and flushes
before CPU 0 branches. No load/branch or write/flush macrostep is assumed. -/
theorem publish_between_load_branch : Run initial cut := by
  exact left (.effect rfl rfl) <| right (.effect rfl rfl) <|
    right (.effect rfl rfl) <| right .flush (.refl _)

/-- The actual runtime branch takes the back edge based on the saved zero,
even though the watched memory has already become one. -/
theorem saved_register_branch : Step cut back ∧ cut.mem 0 = 1 ∧ cut.cpus[0].regs 1 = 0 := by
  exact ⟨⟨0,by decide,_,_,.branch rfl,rfl⟩,rfl,rfl⟩

/-- It then executes the same static load at PC 0 again and exits at PC 2.
The code image contains only one load, not an unrolled sequence of attempts. -/
theorem retry_then_exit : Run cut final := by
  exact left (.branch rfl) <| left (.effect rfl rfl) <| left (.branch rfl) (.refl _)

theorem witness : Run initial final := by
  have join {x y z} (a : Run x y) (b : Run y z) : Run x z := by
    induction a with
    | refl => exact b
    | step h _ ih => exact .step h (ih b)
  exact join publish_between_load_branch retry_then_exit

theorem initial_invariant : Inv initial := by
  refine ⟨by intro a; exact Nat.zero_le _,?_⟩
  intro u hu
  simp [initial] at hu
  rcases hu with rfl | rfl
  · refine ⟨?_,by intro a; simp [zero],by simp [QueueBounded]⟩
    intro o ho
    change Instr.effect o ∈ poll at ho
    simp [poll] at ho
    subst o
    trivial
  · refine ⟨?_,by intro a; simp [zero],by simp [QueueBounded]⟩
    intro o ho
    change Instr.effect o ∈ publish at ho
    simp [publish] at ho
    rcases ho with rfl | rfl <;> simp [booleanOp]

/-- This invariant quantifies over every finite runtime execution and every
iteration count, not just the concrete successful schedule above. -/
theorem every_prefix_safe {y} (run : Run initial y) : Inv y :=
  run_invariant run initial_invariant

def endpoint : Cfg := ⟨[⟨[],observed,[]⟩,⟨[],writer,[]⟩],published⟩

theorem endpoint_match : DataMatch endpoint final := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi hx
  have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
  rcases h with rfl | rfl <;> exact ⟨rfl,rfl⟩

/-- The full interleaved loop execution replays in the original TSO model,
with initial data intact and dynamically synthesized per-CPU effect programs. -/
theorem projected : ∃ c, DataMatch c initial ∧ Reach c endpoint :=
  witness.project endpoint_match

/-- Jump is independently scheduled and can implement a real back edge. -/
theorem jump_back (m : Nat → Nat) :
    Local ⟨[.jump 0],0,zero,[]⟩ m ⟨[.jump 0],0,zero,[]⟩ m := .jump rfl

/-- No inherent progress: a nonempty execution can repeat forever at a static
jump while a producer is never scheduled. No implicit fairness is present. -/
theorem unfair_cycle : Step ⟨[⟨[.jump 0],0,zero,[]⟩,⟨publish,0,zero,[]⟩],zero⟩
    ⟨[⟨[.jump 0],0,zero,[]⟩,⟨publish,0,zero,[]⟩],zero⟩ :=
  ⟨0,by decide,_,_,jump_back zero,rfl⟩

/-- The actual polling program also has a repeatable two-step cycle when the
publisher is not scheduled. Its back edge is not bounded by a code measure. -/
theorem polling_cycle : ∃ middle, Step initial middle ∧ Step middle initial := by
  have hz : upd zero 1 0 = zero := by funext a; simp [upd,zero]
  let middle : Machine := ⟨[⟨poll,1,zero,[]⟩,⟨publish,0,zero,[]⟩],zero⟩
  refine ⟨middle,⟨0,by decide,_,_,.effect rfl ?_,rfl⟩,
    ⟨0,by decide,_,_,.branch rfl,rfl⟩⟩
  simp [exec1,initial,readB,hz,zero]

#print axioms Local.replay
#print axioms Local.image
#print axioms step_project
#print axioms Run.project
#print axioms Local.invariant
#print axioms step_invariant
#print axioms run_invariant
#print axioms step_images
#print axioms run_images
#print axioms publish_between_load_branch
#print axioms saved_register_branch
#print axioms retry_then_exit
#print axioms witness
#print axioms initial_invariant
#print axioms every_prefix_safe
#print axioms endpoint_match
#print axioms projected
#print axioms jump_back
#print axioms unfair_cycle
#print axioms polling_cycle
end FormLang.Sys.Tso.Control.Test
