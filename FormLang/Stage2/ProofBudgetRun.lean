import FormLang.Stage2.ProofBudgetMemory

/-!
# Count-bounded execution at the six proof slots

Fetch and step with the production x86 model until the private return.
The bound is on instructions, not on the simulated hardware's time. Do
not forbid wrapping in the underlying machine: the different parser and
checker monitors are applied separately to the actual run.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open LinuxSeed (guestWords guestBase address imageBase)
open LinuxExec (State Entry Steps view returnIP arena bank)
open LinuxExec.Staging (window initial stack phys ps)

open LinuxExec (fetch tick)
open HostedProof (clear Clean)
variable {bs : Bytes} {fuel left n ip cmd : Nat} {x y : State} {m : RAM} {r : Invocation}

/-- The remaining budget makes the evaluator tail recursive. A fetch or
memory fault and a genuine timeout are all distinct from a guest rejection,
which returns a physical state normally. -/
def drive (bs : Bytes) : Nat → Nat → State → Option (Nat × State)
  | 0, pc, s => if pc = returnIP then some (0,s) else none
  | k+1, pc, s => if pc = returnIP then some (k+1,s) else do
    let op ← fetch bs pc
    let (j,t) ← tick window.env pc s op
    drive bs k j t

theorem sound (h : drive bs fuel ip x = some (left,y)) :
    left ≤ fuel ∧ Steps bs window.env ip x returnIP y (fuel-left) := by
  induction fuel generalizing ip x with
  | zero =>
    simp only [drive,Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨Nat.le_refl _,.refl⟩
  | succ fuel ih =>
    rw [drive] at h
    split at h
    · rename_i stop
      obtain ⟨e,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← e,stop,Nat.sub_self]; exact ⟨Nat.le_refl _,.refl⟩
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,get,⟨_,_⟩,move,endRun⟩ := h
    obtain ⟨limit,path⟩ := ih endRun
    rw [Nat.succ_sub limit]
    exact ⟨by omega,.step get move path⟩

theorem complete (ok : LinuxSeed.verify bs = true) (run : Steps bs window.env ip x returnIP y n)
    (le : n ≤ fuel) : drive bs fuel ip x = some (fuel-n,y) := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  induction fuel generalizing n ip x with
  | zero =>
    obtain rfl : n = 0 := by omega
    cases run
    exact ite_eq_left rfl
  | succ k ih =>
    rw [drive]
    split
    · rename_i stop
      subst ip
      obtain ⟨_,rfl,rfl⟩ := run.boundary_unique file (.inl rfl) .refl (.inl rfl)
      rfl
    rename_i moving
    cases run with
    | refl => exact False.elim (moving rfl)
    | step get move path =>
      simp only [get,move,Option.bind_eq_bind,Option.bind_some,Nat.succ_sub_succ_eq_sub]
      exact ih path (by omega)

def invoke (bs : Bytes) (fuel cmd : Nat) (m : RAM) : Option Invocation := do
  let addr ← address bs cmd
  if addr < imageBase then none else
    let pc := addr - imageBase
    let (rest,y) ← drive bs fuel pc (start m)
    return ⟨window,start m,pc,fuel-rest,y⟩

/-- A normal return does not entail successful arithmetic, a good frame,
or a positive checker verdict. -/
structure Return (bs : Bytes) (fuel cmd : Nat) (m : RAM) (r : Invocation) : Prop where
  bank : r.window = window
  input : r.initial = start m
  slot : address bs cmd = some (imageBase+r.start)
  count : r.count ≤ fuel
  steps : Steps bs r.window.env r.start r.initial returnIP r.final r.count

theorem invoke_iff (ok : LinuxSeed.verify bs = true) :
    invoke bs fuel cmd m = some r ↔ Return bs fuel cmd m r := by
  simp only [invoke,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_left_eq_some,
    pure,Option.some.injEq]
  constructor
  · rintro ⟨a,slot,lo,⟨rest,y⟩,ran,rfl⟩
    exact ⟨rfl,rfl,by dsimp only; rwa [Nat.add_sub_of_le (Nat.le_of_not_gt lo)],
      Nat.sub_le ..,(sound ran).2⟩
  · rintro ⟨bank,input,slot,count,steps⟩
    rw [bank,input] at steps
    refine ⟨_,slot,by omega,(fuel-r.count,r.final),?_,?_⟩
    · rw [Nat.add_sub_cancel_left]; exact complete ok steps count
    · simp only [Nat.add_sub_cancel_left,Nat.sub_sub_self count,← bank,← input]

end FormLang.Stage2.ProofDriver.Budget
