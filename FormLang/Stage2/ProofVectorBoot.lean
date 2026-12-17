import FormLang.Stage2.ProofVectorBootSetup
import FormLang.Stage2.ProofVectorInstalled

/-!
# Consuming a checked, installed RV64V file from reset

`verify_boot` and `ProofGate.Vector.Installed.boot` select the checked
program and file **before** quantifying over reset state and application
inputs. No boot result, source output, termination or successful vector
setup is assumed. `Launch.consume` classifies the resident execution under
`ScalarRAM`, the reachable scalar LD/ST address restriction of VectorMixed.
Missing RAM, rejected vector spans and setup obstructions remain possible.

As in VectorMixed, instruction bytes must remain stable and ordinary RAM
must have the declared backing, with no interference. This is the RV64V
active-lane and static GP-relative projection, not a refinement of live
TLB or physical store behavior. The last instruction is pending. There
is no claim about trap handling, delivery, timing or hardware cycles.
-/
namespace FormLang.Stage2.ProofVector
open Artifact (Bytes)
open Simd.Relocation (offset)
open Simd.VectorPatch (Env Op)
open Simd.VectorMixed (Path Unbounded ScalarRAM Failure unpack native observe fetch fetchRow)

/-- Use the existing direct compiler world to recover witnesses from a
receipt. The application reset counter, registers and data are independent
of that witness and are chosen universally, after verification. -/
theorem verify_boot {files : ProofGate.Files} {tr : ProofGate.Transcript} {file : Bytes}
    (pass : verify files tr file = true) :
    ∃ q p m rows input isa body, Verified files tr file q p m rows input isa body ∧
      ∀ d, ∃ t, Boot.Launch p isa file d t := by
  obtain ⟨_,_,_,_,_,_,_,scalar,ok⟩ := verify_live pass 0 NativeTrapRun.reliable
  exact ⟨_,_,_,_,_,_,_,ok,ok.boot scalar⟩

namespace Boot
variable {p : NamedVector.Program} {isa file : Bytes} {d : Input} {t : NativeBootStub.State}
  {e : Env}

/-- Classify a stop by its native PC, the entire visible state, and the
pending instruction. Faults include the actual compact prefix and row, not
just an unconstrained reason for a terminal native state. -/
inductive Cause (p : NamedVector.Program) (isa : Bytes) (d : Input) (e : Env) :
    Nat → Simd.VectorMixed.Source → Op → Prop where
  | setup {i op} : Obstruction e d i op → Cause p isa d e i d.source op
  | halt {out n} : Capable e d →
      Path (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source p.image.length out n →
      Cause p isa d e (offset p.image p.image.length) out (.rv .ecall)
  | fault {i out n r k op} : Capable e d →
      Path (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source i out n → i < p.image.length →
      Simd.VectorMixed.source (unpack 8 isa) i out = none →
      fetchRow (unpack 8 isa) i = some r → Failure out r k op →
      Cause p isa d e (offset p.image i + k) out op

private theorem finite_or_unbounded {α : Type} (f : Nat → α → Option (Nat × α)) (x : α) :
    (∃ i y n, Path f 0 x i y n ∧ f i y = none) ∨ Unbounded f 0 x := by
  by_cases done : ∃ i y n, Path f 0 x i y n ∧ f i y = none
  · exact .inl done
  right
  intro k
  induction k with
  | zero => exact ⟨_,_,_,Nat.le_refl _,.refl⟩
  | succ k ih =>
    obtain ⟨i,y,n,le,path⟩ := ih
    cases step : f i y with
    | none => exact False.elim (done ⟨_,_,_,path,step⟩)
    | some pair =>
      obtain ⟨j,z⟩ := pair
      exact ⟨_,_,_,Nat.succ_le_succ le,path.trans (.step step .refl)⟩

def Behavior (p : NamedVector.Program) (isa file : Bytes) (d : Input)
    (t : NativeBootStub.State) (e : Env) : Prop :=
  (Capable e d ∧ Unbounded (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source ∧
    Unbounded (native e (code file (bytes t))) 0 (d.project t)) ∨
  ∃ i u n op, Path (native e (code file (bytes t))) 0 (d.project t) i u n ∧
    native e (code file (bytes t)) i u = none ∧ fetch (code file (bytes t)) i = some op ∧
    Cause p isa d e i (observe u) op

/-- All outcomes, with no assumption about which one occurs. In particular
the input need not support vectors or supply successful memory accesses. -/
theorem Launch.consume (h : Launch p isa file d t) (e : Env)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) : Behavior p isa file d t e := by
  unfold Behavior
  by_cases ok : Capable e d
  · have entry := (h.entry_iff e).mpr ok
    rw [h.code_eq]
    rcases finite_or_unbounded (Simd.VectorMixed.source (unpack 8 isa)) d.source with
      ⟨i,out,n,path,stop⟩ | inf
    · right
      have lifted := path
      rw [← h.observation] at lifted
      have bound := (h.correct.simulate (Nat.zero_le _) entry lifted).1
      rcases Nat.eq_or_lt_of_le bound with rfl | lt
      · obtain ⟨u,k,_,run,last,same⟩ := h.correct.halt entry lifted
        refine ⟨_,u,k,_,run,?_,last,?_⟩
        · rw [native,last]; rfl
        · rw [same]; exact .halt ok path
      · obtain ⟨_,_,_,_,_,row,fail,run,hit,stuck,same⟩ :=
          h.correct.fault_after entry lifted lt (safe _ _ _ path) stop
        refine ⟨_,_,_,_,run,stuck,hit,?_⟩
        rw [same]; exact .fault ok path lt stop row fail
    · refine .inl ⟨ok,inf,h.correct.unbounded entry ?_⟩
      rw [h.observation]; exact inf
  · obtain ⟨_,_,_,why,stall⟩ := h.blocked ok
    obtain ⟨_,run⟩ := stall.path
    refine .inr ⟨_,_,_,_,run,stall.stuck,stall.instruction,?_⟩
    rw [stall.same,h.observation]; exact .setup why

/-- Conversely, no additional finite stop is possible. Its instruction is
really present at the stub's returned PC plus the mixed displacement. -/
theorem Launch.stopped (h : Launch p isa file d t)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) {i u n}
    (path : Path (native e (code file (bytes t))) 0 (d.project t) i u n)
    (stop : native e (code file (bytes t)) i u = none) :
    ∃ op, fetch (code file (bytes t)) i = some op ∧ Cause p isa d e i (observe u) op ∧
      t.pc + 4*i + 4 ≤ Backend.Rv64.DIGITS ∧
      Simd.VectorPatch.decode (NativePhysical.readLE (bytes t) (t.pc + 4*i) 4) = some op := by
  rcases h.consume e safe with ⟨_,_,inf⟩ | ⟨_,_,_,op,run,stuck,hit,why⟩
  · exact False.elim (inf.continues path stop)
  obtain ⟨_,_,tail⟩ := path.factor stop run
  obtain ⟨rfl,rfl,_⟩ := tail.stopped stuck
  exact ⟨op,hit,why,h.fetch hit⟩

/-- ECALL with any given observation is equivalent to a compact exit with
that observation *and* setup capability. Neither is an input premise. -/
theorem Launch.halt_iff (h : Launch p isa file d t) (e : Env)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) (out : Simd.VectorMixed.Source) :
    (∃ i u n, Path (native e (code file (bytes t))) 0 (d.project t) i u n ∧
      fetch (code file (bytes t)) i = some (.rv .ecall) ∧ observe u = out) ↔
    Capable e d ∧ ∃ k, Path (Simd.VectorMixed.source (unpack 8 isa))
      0 d.source p.image.length out k := by
  constructor
  · rintro ⟨i,u,n,run,last,same⟩
    obtain ⟨op,hit,why,_⟩ := h.stopped safe run (by rw [native,last]; rfl)
    rw [same] at why
    cases Option.some.inj (hit.symm.trans last)
    cases why with
    | setup bad => exact False.elim (bad.not_ecall rfl)
    | halt ok path => exact ⟨ok,_,path⟩
    | fault _ _ _ _ _ fail => exact False.elim (fail.not_ecall rfl)
  · rintro ⟨ok,n,path⟩
    rw [h.code_eq]
    rw [← h.observation] at path
    obtain ⟨_,_,_,run,hit,same⟩ := h.correct.halt ((h.entry_iff e).mpr ok) path
    exact ⟨_,_,_,run,hit,same⟩

theorem Launch.unbounded_iff (h : Launch p isa file d t) (e : Env)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) :
    Unbounded (native e (code file (bytes t))) 0 (d.project t) ↔
      Capable e d ∧ Unbounded (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source := by
  constructor
  · intro inf
    rcases h.consume e safe with ⟨ok,src,_⟩ | ⟨_,_,_,_,path,stop,_⟩
    · exact ⟨ok,src⟩
    · exact False.elim (inf.continues path stop)
  · rintro ⟨ok,inf⟩
    rw [h.code_eq]
    exact h.correct.unbounded ((h.entry_iff e).mpr ok) (by rw [h.observation]; exact inf)

end Boot

/-- At the joint production gate the known vector source fixes both the
arm and the specific program. From that check alone recover the launch and
all outcomes for each input satisfying the scalar address requirement. -/
theorem Source.verifyAny_boot {files : ProofGate.Files} {tr : ProofGate.Transcript} {file : Bytes}
    {q : ProofSource.Plan} {p : NamedVector.Program} (src : Source files q p)
    (pass : ProofGate.verifyAny files tr file = true) :
    ∃ m rows input isa body, Verified files tr file q p m rows input isa body ∧
      ∀ d, ∃ t, Boot.Launch p isa file d t ∧
        ∀ e, ScalarRAM (unpack 8 isa) 0 d.source → Boot.Behavior p isa file d t e := by
  rcases ProofGate.verifyAny_iff.mp pass with scalar | vector
  · obtain ⟨_,_,_,_,ok⟩ := ProofGate.verify_iff.mp scalar
    exact False.elim (ok.input.disjoint_vector ok.source src)
  obtain ⟨_,_,_,_,_,_,_,ok,boot⟩ := verify_boot vector
  obtain ⟨rfl,rfl⟩ := src.unique ok.source
  refine ⟨_,_,_,_,_,ok,?_⟩
  intro d
  obtain ⟨_,launch⟩ := boot d
  exact ⟨_,launch,launch.consume⟩

end FormLang.Stage2.ProofVector

namespace FormLang.Stage2.ProofGate.Vector
open Artifact (Bytes)
universe u

/-- Preserve the same monitored batch, two extractions and compact proof
image as `Installed.cold`, and boot the very file read at the destination. -/
theorem Installed.boot {b : Scalar.Host} {v : SimdGuest.Host.Window}
    {after : Bool × HostPath.Files} {s : HostPath.Parts} {file : Bytes}
    (h : Installed.{u} b v after s file) :
    ∃ d tr, Jobs.{u} b v d tr ∧ d.file = file ∧
      NativeFileProtocol.extract (d.mem v) d.program.text.length = some file ∧
      NativeFileProtocol.extract (ProofVector.post d.program d.cold) d.program.text.length = some file ∧
      (d.snapshot v).image = d.rows.flatten ∧
      ProofVector.Verified d.files (d.receipt b) file d.plan d.program d.cold d.rows
        d.packet d.image d.body ∧
      ∀ input, ∃ t, ProofVector.Boot.Launch d.program d.image file input t := by
  obtain ⟨_,_,jobs,_,rfl,_,_,_,_,ok⟩ := h.execution
  have data := jobs.origin.copied
  exact ⟨_,_,jobs,rfl,data.linux,data.cold,data.isa,ok,ok.boot jobs.origin.both.cold⟩

end FormLang.Stage2.ProofGate.Vector
