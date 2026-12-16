import FormLang.Stage2.ProofVectorReceipt
import FormLang.Simd.VectorMixed

/-! The patched application is read from bytes, not an instruction list
supplied to the correctness theorem. The source side of the mixed machine
is the compact ISA recovered from the *same* named program. The scalar
compiler runs through its monitor. VectorMixed models application execution
from payload entry to ECALL or a fault, not the vector boot or trap path. -/
namespace FormLang.Stage2.ProofVector
open NativeBootstrap NativeTrapRun Simd.Relocation Simd.Relocation.VectorPlan
open NamedVector (Program)
open ProofGate (Files Passed Transcript)
open HostFile (Directory Request)
open Artifact (Bytes)

variable {files : Files} {q : ProofSource.Plan} {p : Program} {m : Nat → Nat}
  {file input image body : Bytes} {rows : List (List Nat)} {hw : World} {counter : Nat}
  {t u : Transcript} {d : Directory} {r : Request}

/-- All witnesses of a successful vector receipt, including the actual
stage input and checked publication results for *all* outgoing requests. -/
structure Verified (files : Files) (t : Transcript) (file : Bytes) (q : ProofSource.Plan)
    (p : Program) (m : Nat → Nat) (rows : List (List Nat)) (input image body : Bytes) : Prop where
  source : Source files q p
  emission : Emission p.image (raw m) rows input image body
  stage : Staged p.records m p.text.length input rows (patched p.image (raw m))
  passed : Passed true q (snapshot q rows (patched p.image (raw m))) t
  reloaded : Reloaded m (patched p.image (raw m)) p.text.length body file
  result : Result files m file
  correct : Simd.VectorMixed.Correct p.image image (file.drop 0x5000)

theorem verify_live (pass : verify files t file = true) (counter : Nat) (allowed : Reliable hw) :
    ∃ q p m rows input image body, Scalar hw counter p m ∧
      Verified files t file q p m rows input image body := by
  obtain ⟨q,p,src⟩ := source_of_verify pass
  obtain ⟨m,rs,i,a,b,s,out,stage⟩ := live src.admitted counter allowed
  obtain ⟨checked,rfl⟩ := (src.agreement s out).mp pass
  have reload := s.reloaded out
  refine ⟨_,_,_,_,_,_,_,s,src,out,stage,checked,reload,src.result s out stage,?_⟩
  rw [reload.suffix]
  exact Simd.VectorMixed.emission_correct src.admitted.checked.valid out

theorem verify_unique {other} (a : verify files t file = true) (b : verify files u other = true) :
    file = other := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := verify_live a 0 reliable
  exact (checked.result.unique _ _ b).symm

/-- Every successful publication is for the compacted, proof-checked ISA
and reloaded patched application, never its scalar reservation skeleton.
Every unsuccessful publication leaves the destination unchanged. -/
theorem Source.install (src : Source files q p) (counter : Nat) (allowed : Reliable hw) :
    ∃ m file, Scalar hw counter p m ∧ Result files m file ∧
      ∀ t d r, let out := publish files m t d r
        (out.1 = false → out.2 r.name = d r.name) ∧
          (out.1 = true ↔ verify files t file = true ∧ HostFile.Accepted d r file) ∧
          (out.1 = true → out.2 r.name = some file ∧
            ∃ rs i a b, Verified files t file q p m rs i a b) := by
  obtain ⟨m,rs,i,a,b,s,out,stage⟩ := live src.admitted counter allowed
  have h := src.result s out stage
  refine ⟨_,_,s,h,?_⟩
  intro tr dir req
  dsimp only
  refine ⟨fun bad => by rw [h.entry,bad]; rfl,h.success,?_⟩
  intro ok
  have accepted := (h.success.mp ok).1
  have reload := s.reloaded out
  refine ⟨h.entry.trans (ite_eq_left ok),_,_,_,_,src,out,stage,
    ((src.agreement s out).mp accepted).1,reload,h,?_⟩
  rw [reload.suffix]
  exact Simd.VectorMixed.emission_correct src.admitted.checked.valid out

/-- The installer does not select a different program by changing an
output path, service response, logical tactic proof or dependent witness. -/
theorem Verified.installed (ok : Verified files t file q p m rows input image body)
    (stored : (publish files m u d r).1 = true) :
    (publish files m u d r).2 r.name = some file ∧
    HostPacking.pack 8 rows.flatten = some image ∧
    payloadWords file = some (patched p.image (raw m)) ∧
    Simd.VectorMixed.Correct p.image image (file.drop 0x5000) :=
  ⟨ok.result.entry.trans (ite_eq_left stored),ok.emission.isa,ok.reloaded.words,ok.correct⟩

end FormLang.Stage2.ProofVector
