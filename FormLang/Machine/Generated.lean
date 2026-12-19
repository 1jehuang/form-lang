import FormLang.Machine.VectorGenerated
import FormLang.Machine.ScalarWords
import FormLang.Stage2.ProofHostResult

/-! The input to these proofs is the compiler's publication result, not
    success of the independent machine checker. In particular we identify
    the exact words in the proof snapshot with the separately serialized
    Form ISA, and the consumed file with the one reset will execute. -/
namespace FormLang.Machine.Generated
open Isa Stage2 Stage2.ProofGate
open Stage2.Artifact (Bytes)

def bytes (xs : Bytes) : ByteArray := ⟨xs.toArray⟩

/-- The scalar case covers the common proof-gate language. The mixed case
    recovers the original named program even though the wire coordinates
    differ from the reservation coordinates used during lowering. -/
def Executes (files : Files) (tr : Transcript) (file : Bytes) (cells : List Nat) : Prop :=
  ∃ isa, HostPacking.pack 8 cells = some isa ∧ (
    (∃ q cs ast xs, Verified files tr file q cs ast xs ∧ cells = assemble (compile ast) ∧
      Target.check (bytes isa) (bytes file) .rv64 = some (compile ast) ∧
      ∀ data, RVCold.Executes (compile ast) (bytes file) data) ∨
    (∃ q p m rows input body, ProofVector.Verified files tr file q p m rows input isa body ∧
      cells = rows.flatten ∧ VectorCheck.recover (bytes isa) = some p.image ∧
      VectorCheck.check (bytes isa) (bytes file) = true ∧
      VectorBoot.Executes (bytes isa) (bytes file) p.image))

variable {files : Files} {tr : Transcript} {file : Bytes}

theorem scalar {q cs ast xs} (h : Verified files tr file q cs ast xs) :
    Executes files tr file (assemble (compile ast)) := by
  have act := ScalarWords.accepted h.lower h.size
  have eq : bytes file = NativeBootstrap.compilerImage xs := by
    rw [←h.exact,bytes,Array.toArray_toList]
  refine ⟨_,PackedWire.pack (ScalarWords.fit h.lower h.size),.inl ⟨_,_,_,_,h,rfl,?_,?_⟩⟩
  · rw [eq]; exact act
  · rw [eq]; exact RVCold.rv64 act

theorem mixed {q p m rows input isa body}
    (h : ProofVector.Verified files tr file q p m rows input isa body) :
    Executes files tr file rows.flatten := by
  obtain ⟨src,accepted⟩ := VectorGenerated.receipt h
  obtain ⟨_,eq,run⟩ := VectorBoot.cold accepted
  cases Option.some.inj (eq.symm.trans src)
  exact ⟨_,h.emission.isa,.inr ⟨_,_,_,_,_,_,h,rfl,src,accepted,run⟩⟩

/-- A fresh validator need not be supplied a plan, AST, ISA, or associated
    compiler run. Neither publication branch presupposes machine acceptance. -/
theorem issued (pass : verifyAny files tr file = true) : ∃ cells, Executes files tr file cells := by
  rcases verifyAny_iff.mp pass with s | v
  · obtain ⟨_,_,_,_,h⟩ := verify_iff.mp s
    exact ⟨_,scalar h⟩
  · obtain ⟨_,_,_,_,_,_,_,_,h⟩ := ProofVector.verify_live v 0 NativeTrapRun.reliable
    exact ⟨_,mixed h⟩


/-- Both seed identities are still checked by the release gate, but the
    execution theorem uses the input closure and the actual file operand. -/
theorem checkedBuild {core host obs path}
    (pass : ProofGate.checkedBuild core host obs path tr file = true) :
    ∃ fs cells, ProofInbox.load obs path = some fs ∧ Executes fs tr file cells := by
  rw [ProofGate.checkedBuild,Bool.and_eq_true] at pass
  obtain ⟨_,fs,reads,valid⟩ := checksAny.mp pass.2
  obtain ⟨_,ok⟩ := issued valid
  exact ⟨_,_,reads,ok⟩

open Toolchain
universe u

/-- The exact file read by the consumer executes the ISA measured at the
    caller's proof gate. No free choice of a post-hoc ISA witness. -/
theorem installed {b v after dest d c} (h : Installed b v after dest file d c) :
    Executes d.files (d.evidence b) file d.snapshot.image := by
  rcases h.cold.{0} with ⟨_,_,_,_,_,_,s,snap,_⟩ | ⟨_,_,_,_,_,_,_,_,v,snap,_⟩
  · rw [snap,s.measured]
    exact scalar s.verified
  · rw [snap]
    exact mixed v

/-- Source discovery, compilation, proof-call result, installation, ISA
    recovery and cold execution. The OS contract is unchanged. -/
theorem end_to_end {b v} (boot : Vector.Boot b v) (calls : Services b v)
    (target : Toolchain.Target b v) :
    Survey b.seed b.reads ∧ ∃ after, Outcome b v after ∧
      (after.1 = false → ∀ s, Scalar.Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ s out d c, Installed b v after s out d c ∧
        Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧
        Executes d.files (d.evidence b) out d.snapshot.image) := by
  obtain ⟨survey,after,result,no,yes⟩ := Toolchain.end_to_end.{u} boot calls target
  refine ⟨survey,after,result,no,fun ok => ?_⟩
  obtain ⟨_,_,_,_,h,proof,_⟩ := yes ok
  exact ⟨_,_,_,_,h,proof,installed h⟩

end FormLang.Machine.Generated
