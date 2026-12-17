import FormLang.Stage2.HostedCompileBuild
import FormLang.Stage2.HostedCompileChecked

/-!
# Actual compiler caller from the module return to the proof verdict

A checked path of slot 23 with physical executions for each command, not
a continuous native trace of the host-to-host dispatches. The root and
jobs came from the same module. Both the independent receipt and the ELF
descriptor refer to the one in-place candidate. A failed instruction or
arithmetic audit of a reached proof service is **not** a refusal.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofGate
open ProofDriver (RAM)
open Artifact (Bytes)
open HostPort (Fits)
open ProofSource (Plan)
open TermQuote (Snapshot)

variable {seed file : Bytes} {files : Files} {p : Plan} {snap : Snapshot} {s t u z : St}
  {g : RAM} {e : Event} {es fs : List Event} {ws cs : List Nat} {fuel : Nat}

open ProofDriver.Budget (audit ports Incomplete)
universe v

/-- A stopped caller with an actual proof command as its last service. -/
structure Checked (seed : Bytes) (fuel : Nat) (files : Files) (p : Plan) (s z : St)
    (es : List Event) (e : Event) (snap : Snapshot) (file : Bytes) : Prop where
  chain : ∃ t, Built seed files p s t es snap file ∧ Judged seed fuel p t z e

/-- From the module return through the final status store, including a
proof refusal, the caller's argument window is unchanged. -/
theorem Checked.arguments (h : Checked seed fuel files p s z es e snap file) : Resolve.Arguments s z := by
  obtain ⟨_,b,j⟩ := h.chain
  exact b.args.trans j.arguments

theorem Driver.bounded (d : Driver seed fuel e) : HostPort.Bounded e.after := by
  obtain ⟨_,_,_,_,y,_,_,_,_,eq⟩ := d.execution
  rw [eq]
  exact (HostPort.view_fits SimdGuest.Host.Witness.window y (n := 23) (by decide)).mem

namespace Checked
variable (c : Checked seed fuel files p s z es e snap file)
include c

theorem path : Run B.after_242 s B.halt z (es ++ [e]) := by
  obtain ⟨_,b,j⟩ := c.chain
  exact Run.trans b.path j.path

theorem replies : HostPort.Replies (es ++ [e]) := by
  obtain ⟨_,b,j⟩ := c.chain
  refine List.forall_mem_append.mpr ⟨b.replies,?_⟩
  intro ev hit _
  cases List.mem_singleton.mp hit
  exact j.driver.bounded

theorem receipt : Agrees files p snap file := by
  obtain ⟨_,b,_⟩ := c.chain
  exact b.replay

/-- These describe the live buffer even on proof refusal. Whether the caller
may publish it is a separate branch on diagnostic word 75. -/
theorem descriptor (src : From true files p) : z.mem 72 = 3700000 ∧ z.mem 73 = file.length ∧ z.mem 74 = 4 ∧
    HostPacking.pack (z.mem 74) (ProofDriver.read z.mem (z.mem 72) (z.mem 73 / z.mem 74)) = some file ∧
    At z.mem 2100000 snap.image ∧ At z.mem 3705120 snap.payload ∧ At z.mem 800000 snap.source := by
  obtain ⟨t,b,j⟩ := c.chain
  obtain ⟨base,count,width,data,payload,image⟩ := j.candidate
  have packed : HostPacking.pack32 (Candidate.elf t) = some file := by
    rw [HostPacking.pack32_exact,Artifact.packElf_exact]
    exact ⟨fun w hit => Nat.lt_succ_of_le (j.valid.words w hit),b.product.bytes.symm⟩
  have len := HostPacking.pack_length (width := 4) packed
  simp only [← b.product.snapshot,packet]
  refine ⟨base,count.trans len.symm,width,?_,image,payload,?_⟩
  · rw [base,count,width,Nat.mul_div_cancel_left _ (by decide : 0 < 4),ProofDriver.read_eq data]
    exact packed
  have bound := (Jobs.bounds src).program
  exact At_frame (j.layout.root b.product.pending.program bound) fun i lo hi =>
    j.keep i (by omega) (by unfold HostedProof.Protected; omega)

theorem decision (ok : LinuxSeed.verify seed = true) (src : From true files p) :
    (z.mem 75 = 0 ↔ Walk p e.before (ports seed fuel) ∧
      Claims.{v} true files p snap (evidence p e.before (ports seed fuel)) ∧
      CheckedHeap.{v} p snap e.before (ports seed fuel)) ∧
    (z.mem 75 ≠ 0 ↔ FirstFault p e.before (ports seed fuel)) := by
  obtain ⟨_,b,j⟩ := c.chain
  rw [← b.product.snapshot]
  exact j.decision ok src

theorem accepted (ok : LinuxSeed.verify seed = true) (src : From true files p) (yes : z.mem 75 = 0) :
    verifyAny files (evidence p e.before (ports seed fuel)) file = true ∧
    ∀ tr other, verifyAny files tr other = true → file = other := by
  have proof := ((c.decision.{0} ok src).1.mp yes).2.1.checked
  exact ⟨(c.receipt _ _).mpr ⟨proof,rfl⟩,fun tr other pass => ((c.receipt tr other).mp pass).2⟩

end Checked

/-- A prefix only. The final store and all subsequent source commands
are intentionally absent. The problem names a parser or checker of a
reached job, not an arbitrary later job in the input. -/
structure Unmeasured (seed : Bytes) (fuel : Nat) (files : Files) (p : Plan) (s z : St)
    (es : List Event) (snap : Snapshot) (file : Bytes) : Prop where
  chain : ∃ t, Built seed files p s t es snap file ∧ Run B.final_image t B.before_487 z [] ∧
    Candidate.Copied t z
  problem : Incomplete seed fuel (sent z)

theorem Unmeasured.path (c : Unmeasured seed fuel files p s z es snap file) :
    Run B.after_242 s B.before_487 z es := by
  obtain ⟨_,b,last,_⟩ := c.chain
  exact Run.thenSilent b.path last

theorem ModuleReady.decide_build (pre : ModuleReady p s) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) (fit : Fits s) (fuel : Nat) :
    (∃ t es, Stopped seed files s t es) ∨
    (∃ t es snap file, Unmeasured seed fuel files p s t es snap file) ∨
    ∃ z es e snap file, Checked seed fuel files p s z es e snap file := by
  rcases pre.build ok src fit with stop | ⟨t,es,snap,file,b⟩
  · exact .inl stop
  obtain ⟨u,path,copy⟩ := Candidate.success b.product.input b.product.valid
  right
  cases tests : audit seed fuel (sent u) with
  | false => exact .inl ⟨_,_,_,_,⟨_,b,path,copy⟩,(ProofDriver.Budget.incomplete_iff ok).mpr tests⟩
  | true =>
    obtain ⟨z,e,j⟩ := judge ok src b.product.input b.product.pending (b.fits fit) path copy tests
    exact .inr ⟨z,es,e,snap,file,t,b,j⟩

end FormLang.Stage2.HostedCompile
