import Lean
import FormLang.Backend.X64GuardBaseEnv

/-! A peer overwrites the shared word the GP-relative loop loads through RSI. -/
namespace FormLang.Backend.X64.TsoCfg.Base.Env.Regression
open Isa Sys.Tso Control.Fence GuardEnv

private def zero : Nat → Nat := fun _ => 0
private def pinned : List UInt8 := [
  0x0f,0xae,0xf0, 0x48,0x8b,0x01, 0xe9,0,0,0,0, 0x48,0x89,0x01,
  0xe9,0,0,0,0, 0x48,0x85,0xc0, 0x0f,0x84,0xe4,0xff,0xff,0xff]
private def virtualLoop : List Control.Instr :=
  [.effect (.basic (.ld 16 1)), .effect (.basic (.st 1 16)), .branchZero 16 0]
private def allocatedBytes := (pinned.set 5 6).set 13 6
private theorem mapped : Homes.emit virtualLoop = some allocatedBytes := by decide +kernel

private def ptr : Base.Mask := fun r => r == 1
private def rebased : Control.Machine := ⟨[⟨virtualLoop,0,upd zero 1 7,[]⟩],upd zero 7 65535⟩
private def bytes := upd zero 4152 65535

private theorem prepared : Base.Ready 4096 ptr rebased bytes := by
  refine ⟨rfl,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · funext a
    change upd zero 7 65535 a = upd zero 4152 65535 (4096+8*a)
    simp [upd,zero,show 4096+8*a = 4152 ↔ a = 7 by omega]
  · intro a; simp [bytes,upd,zero,W64]; split <;> decide
  · intro a; simp [rebased,upd,zero,W64]; split <;> decide
  · intro u hu; obtain rfl := List.mem_singleton.mp hu
    refine ⟨?_,?_,by simp⟩
    · intro o ho; simp [virtualLoop] at ho; rcases ho with rfl | rfl <;> trivial
    · intro a; simp [upd,zero,W64]; split <;> decide
  · intro u hu; obtain rfl := List.mem_singleton.mp hu; decide
  · intro u hu i hi; obtain rfl := List.mem_singleton.mp hu
    simp [ptr] at hi; subst i; decide

private theorem images : Homes.Images rebased (fun _ => allocatedBytes) := by
  intro j hj; have : j = 0 := by simp [rebased] at hj; omega
  subst j; exact mapped

/-- Peer value at physical 4152, i.e. source word 7. -/
private def peer := upd bytes 4152 42

/-- Peer write to the shared word, guard, then the load decodes with an empty
FIFO, and the source trace observes word 7 = 42. -/
theorem shared_word :
    let x := compileMachine (transform (Homes.allocate (Base.prepare 4096 ptr rebased bytes)))
    let a := x.cpus[0]
    let y : Machine := ⟨[a],peer⟩
    let z : Machine := ⟨[{a with pc := a.pc+1}],peer⟩
    Prefix.Trace EnvStep x [x,y,z] ∧ z.cpus[0].buf = [] ∧
      ∃ ss, Prefix.Trace SourceStep rebased ss ∧ ∃ t ∈ ss, t.mem 7 = 42 := by
  intro x a y z
  have tr : Prefix.Trace EnvStep x [x,y,z] := by
    have f : EnvStep x y := Or.inr ⟨rfl,fun i => by
      simp only [y,peer,bytes,upd,zero]; split <;> (try split) <;> decide⟩
    have g : EnvStep y z :=
      Or.inl ⟨0,by simp [y],_,_,.issue (.data (i := .mfence) (by decide +kernel) .fence),rfl⟩
    exact .next f (.next g (.stop _))
  obtain ⟨⟨ss,run,aligned⟩,loads⟩ := checked_trace prepared images tr
  have zin : z ∈ [x,y,z] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have drained := (loads (by simp [rebased]) z zin 0 (by simp [z]) (by simp [rebased]) 0 6
    (by decide +kernel)).1
  obtain ⟨t,ht,obs⟩ := aligned.right_mem z zin
  refine ⟨tr,drained,ss,run,t,ht,?_⟩
  rw [(Base.observations obs).1]; rfl

open Lean in
run_meta do
  for n in #[``Base.Env.checked_trace, ``shared_word] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Base.Env.Regression
