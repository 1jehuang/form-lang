import Lean
import FormLang.Backend.X64GuardEnv

/-! Regressions: drained loads survive a peer writing the very cell loaded. -/
namespace FormLang.Backend.X64.TsoCfg.GuardEnv.Regression
open Isa Sys.Tso Control.Fence

private def zero : Nat → Nat := fun _ => 0
private def loop : List Control.Instr :=
  [.effect (.basic (.ld 0 1)), .effect (.basic (.st 1 0)), .branchZero 0 0]
private def clean : Control.Machine := ⟨[⟨loop,0,zero,[]⟩],zero⟩
private def image : List XInstr :=
  [.mfence, .ld 0 1, .jmp 1, .st 1 0, .jmp 1, .test 0, .jz (-6)]
example : lower (place loop) = image := rfl

private theorem words : WordInv clean := by
  refine ⟨fun _ => by simp [clean,zero,W64],?_⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨?_,fun _ => by simp [zero,W64],by simp⟩
  intro o ho
  simp [loop] at ho
  rcases ho with rfl | rfl <;> trivial

/-- Peer value written at the loaded cell 0, a full-width word. -/
private def peer : Nat → Nat := upd zero 0 (W64 - 1)

private def s0 : Machine := ⟨[⟨image,0,zero,[],false⟩],zero⟩
private def s1 : Machine := ⟨[⟨image,0,zero,[],false⟩],peer⟩
private def s2 : Machine := ⟨[⟨image,1,zero,[],false⟩],peer⟩

/-- Foreign write to the shared cell, then the guard; the load is next. -/
theorem trace : Prefix.Trace EnvStep (compileMachine (transform clean)) [s0,s1,s2] := by
  have f : EnvStep s0 s1 := Or.inr ⟨rfl,fun a => by
    simp only [s1,peer,upd,zero]; split <;> simp [W64]⟩
  have g : EnvStep s1 s2 :=
    Or.inl ⟨0,by simp [s1],_,_,.issue (.data (i := .mfence) rfl .fence),rfl⟩
  exact .next f (.next g (.stop _))

theorem drained_after_peer : (s2.cpus[0]).buf = [] :=
  load_drained trace words (by simp [clean]) (x := s2) (by simp) (by simp [s2])
    (rd := 0) (ra := 1) rfl

/-- Control: without guards the same shape loads with a pending store. -/
private def raw : List XInstr := [.st 1 0, .ld 0 1]
example : ∃ y, Step ⟨[⟨raw,0,fun _ => 1,[],false⟩],zero⟩ y ∧
    ∃ u ∈ y.cpus, fetch u = some (.ld 0 1) ∧ u.buf ≠ [] := by
  refine ⟨_,⟨0,by simp,_,_,.issue (.data (i := .st 1 0) rfl .store),rfl⟩,_,.head _,rfl,by simp⟩

/-! Allocated: source r16 lives in RAX and r1 in RSI; the bytes are fixed. -/
private def pinned : List UInt8 := [
  0x0f,0xae,0xf0, 0x48,0x8b,0x01, 0xe9,0,0,0,0, 0x48,0x89,0x01,
  0xe9,0,0,0,0, 0x48,0x85,0xc0, 0x0f,0x84,0xe4,0xff,0xff,0xff]
private def virtualLoop : List Control.Instr :=
  [.effect (.basic (.ld 16 1)), .effect (.basic (.st 1 16)), .branchZero 16 0]
private def allocatedBytes := (pinned.set 5 6).set 13 6
private def original : Control.Machine := ⟨[⟨virtualLoop,0,zero,[]⟩],zero⟩

private theorem mapped : Homes.emit virtualLoop = some allocatedBytes := by decide +kernel

private theorem images : Homes.Images original (fun _ => allocatedBytes) := by
  intro j hj; have : j = 0 := by simp [original] at hj; omega
  subst j; exact mapped

private theorem owords : WordInv original := by
  refine ⟨fun _ => by simp [original,zero,W64],?_⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨?_,fun _ => by simp [zero,W64],by simp⟩
  intro o ho
  simp [virtualLoop] at ho
  rcases ho with rfl | rfl <;> trivial

/-- A peer stores a full word into the cell about to be loaded, the guard
retires and the next native instruction decodes as that load with an empty FIFO. -/
theorem allocated_peer :
    let x := compileMachine (transform (Homes.allocate original))
    let a := x.cpus[0]
    let y : Machine := ⟨[a],peer⟩
    let z : Machine := ⟨[{a with pc := a.pc+1}],peer⟩
    Prefix.Trace EnvStep x [x,y,z] ∧ fetch z.cpus[0] = some (.ld 0 6) ∧
      z.cpus[0].buf = [] ∧ dec ((allocatedBytes.map UInt8.toNat).drop
        (bpos z.cpus[0].image z.cpus[0].pc.toNat)) = some (.ld 0 6,blen (.ld 0 6)) := by
  intro x a y z
  have tr : Prefix.Trace EnvStep x [x,y,z] := by
    have f : EnvStep x y := Or.inr ⟨rfl,fun a => by
      simp only [y,peer,upd,zero]; split <;> simp [W64]⟩
    have g : EnvStep y z :=
      Or.inl ⟨0,by simp [y],_,_,.issue (.data (i := .mfence) rfl .fence),rfl⟩
    exact .next f (.next g (.stop _))
  have ld : fetch z.cpus[0] = some (.ld 0 6) := rfl
  exact ⟨tr,ld,homes_load_bytes images owords (by simp [original]) tr (x := z) (by simp)
    0 (by simp [z]) (by simp [original]) ld⟩

/-- The same peer write reappears in the original source trace, and the
sampled source memory at the last state holds the peer's word. -/
theorem allocated_source :
    let x := compileMachine (transform (Homes.allocate original))
    let a := x.cpus[0]
    let z : Machine := ⟨[{a with pc := a.pc+1}],peer⟩
    ∃ ss, Prefix.Trace SourceStep original ss ∧ ∃ u ∈ ss, u.mem 0 = W64 - 1 := by
  intro x a z
  obtain ⟨tr,_⟩ := allocated_peer
  obtain ⟨ss,run,aligned⟩ := homes_trace images.admitted owords tr
  obtain ⟨u,hu,rel⟩ := aligned.right_mem z (by simp only [List.mem_cons]; exact .inr (.inr (.inl rfl)))
  exact ⟨ss,run,u,hu,by rw [(Homes.observations rel).1]; rfl⟩

open Lean in
run_meta do
  for n in #[``env_sim, ``load_drained, ``place_safe_env, ``drained_after_peer, ``load_bytes, ``homes_load_bytes, ``image_at, ``allocated_peer, ``homes_trace, ``allocated_source] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.GuardEnv.Regression
