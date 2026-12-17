import FormLang.Stage2.ProofVectorBootEntry

/-!
# First fetched row of a checked RV64V application

The image itself contains the S-mode CSR operation and the check of vl.
Use the mixed instruction machine on physical words at the stub's return,
not a scan over an externally supplied patch. `none` is still the end of
normal completion, not a claim about a particular trap or its delivery.
-/
namespace FormLang.Stage2.ProofVector
open Artifact (Bytes)
open Simd.Relocation (ScalarPayload patched offset)
open Simd.VectorPatch (Env Op Ready initialized expansion execute_init initialized_ready
  initialized_frame bank_setX issue)
open Simd.VectorMixed (Correct Entry unpack observe Path native fetch fetchRow execute Stalled
  Located located_patch patch_path setup_rejected)

/-- One source image, one installed file and one physical startup. The
reservation witnesses the origin of the patch but is never fetched. -/
structure Boot.Launch (p : NamedVector.Program) (isa file : Bytes) (d : Boot.Input)
    (t : NativeBootStub.State) : Prop extends Boot.Start file d t where
  correct : Correct p.image isa (file.drop 0x5000)
  payloadRead : NativeBootstrap.payloadWords file = some (Boot.code file (Boot.bytes t))
  payload : ∃ raw, ScalarPayload p.image raw ∧ Boot.code file (Boot.bytes t) = patched p.image raw

variable {files : ProofGate.Files} {tr : ProofGate.Transcript} {file isa body input : Bytes}
  {q : ProofSource.Plan} {p : NamedVector.Program} {m : Nat → Nat} {rows : List (List Nat)}
  {hw : NativeTrapRun.World} {counter : Nat}

theorem Verified.boot (ok : Verified files tr file q p m rows input isa body)
    (scalar : Scalar hw counter p m) (d : Boot.Input) : ∃ t, Boot.Launch p isa file d t := by
  obtain ⟨_,_,fits,commit⟩ := scalar.committed
  obtain ⟨t,start⟩ := (Boot.image commit fits ok.reloaded).start d
  have words : Boot.code file (Boot.bytes t) = patched p.image (raw m) := by
    have packed := ok.emission.payload
    rw [start.code_eq,ok.reloaded.suffix,unpack,HostPacking.pack_length packed,
      Nat.mul_div_cancel_left _ (by decide : 0 < 4),HostPacking.unpack_pack packed]
  exact ⟨t,start,ok.correct,ok.reloaded.words.trans (congrArg some words.symm),
    raw m,ok.emission.scalar,words⟩

namespace Boot
variable {d : Input} {t : NativeBootStub.State} {e : Env}

private theorem head (p : NamedVector.Program) :
    p.image[0]? = some (.vector (.init p.groups.length)) := rfl

private theorem groups (p : NamedVector.Program) :
    ∀ n, Simd.Relocation.Plan.init p.groups.length = .init n → n ≤ 16 := by
  rintro n eq
  cases eq
  exact p.declared.bank.2.1

/-- The compact side is loaded from the actual packed ISA. -/
theorem Launch.first (h : Launch p isa file d t) :
    fetchRow (unpack 8 isa) 0 = some (.vector (.init p.groups.length)) := by
  obtain ⟨_,hit,site⟩ := h.correct.site (List.getElem?_eq_some_iff.mp (head p)).choose
  cases site with
  | setup _ row _ => rw [head p] at row; cases row; exact hit
  | vector pos | basic pos | control pos => exact False.elim (Nat.lt_irrefl 0 pos)

theorem Launch.located (h : Launch p isa file d t) :
    Located (code file (bytes t)) 0 (expansion (.init p.groups.length)) := by
  obtain ⟨_,payload,equal⟩ := h.payload
  rw [equal]
  exact located_patch payload (head p) (groups p)

private theorem load_mask (h : Launch p isa file d t) (e : Env) :
    native e (code file (bytes t)) 0 (d.project t) = some (1,(d.project t).setX 4 512) := by
  rw [native,h.located 0 (.rv (.addi 4 0 512)) rfl]
  rfl

/-- Before VSETIVLI, x4 actually contains bit 9 and the projected VS is on,
even when the input configuration was disabled. -/
theorem Launch.enable (h : Launch p isa file d t) (can : e.writableVS = true) :
    Path (native e (code file (bytes t))) 0 (d.project t) 2
      { (d.project t).setX 4 512 with cfg := { d.cfg with enabled := true } } 2 ∧
    fetch (code file (bytes t)) 2 = some (.vset4 4) := by
  refine ⟨.step (load_mask h e) (.step ?_ .refl),h.located 2 _ rfl⟩
  rw [native,h.located 1 (.csrsStatus 4) rfl,Option.bind_some,execute,issue,ite_eq_left can]
  simp (disch := decide) only [Simd.VectorPatch.rd_setX]
  rw [show (512 : Simd.Word).getLsbD 9 = true from rfl,Bool.or_true]
  rfl

/-- No permission: stop at the actual CSRS, not VSETIVLI or the EBREAK. -/
theorem Launch.denied (h : Launch p isa file d t) (no : e.writableVS = false) :
    Stalled e (code file (bytes t)) 0 (d.project t) 1 ((d.project t).setX 4 512) (.csrsStatus 4) := by
  have status := h.located 1 (.csrsStatus 4) rfl
  refine ⟨⟨1,.step (load_mask h e) .refl⟩,status,?_,?_⟩
  · rw [native,status,Option.bind_some,execute,issue,ite_eq_right (by simp [no])]
    rfl
  · rw [observe,bank_setX _ _ _ (by decide)]; rfl

/-- Nontrapping vtype rejection or too small VLMAX: the check of vl
reaches the actual EBREAK at slot 5, before any group initialization. -/
theorem Launch.rejected (h : Launch p isa file d t) (can : e.writableVS = true)
    (bad : e.e64m2 = false ∨ d.cfg.vlen < 128) :
    ∃ u, Stalled e (code file (bytes t)) 0 (d.project t) 5 u .ebreak := by
  obtain ⟨_,payload,equal⟩ := h.payload
  rw [equal]
  exact setup_rejected payload (head p) p.declared.bank.2.1 can bad

/-- The only two setup frontiers of this projection, both before any
application data access. The first requires no assumption on e64m2 or VLEN. -/
inductive Obstruction (e : Env) (d : Input) : Nat → Op → Prop where
  | denied : e.writableVS = false → Obstruction e d 1 (.csrsStatus 4)
  | rejected : e.writableVS = true → (e.e64m2 = false ∨ d.cfg.vlen < 128) →
      Obstruction e d 5 .ebreak

theorem Obstruction.not_ecall {i : Nat} {op : Op} (bad : Obstruction e d i op) :
    op ≠ .rv .ecall := by cases bad <;> simp

theorem Launch.blocked (h : Launch p isa file d t) (bad : ¬ Capable e d) :
    ∃ i u op, Obstruction e d i op ∧
      Stalled e (code file (bytes t)) 0 (d.project t) i u op := by
  cases can : e.writableVS with
  | false => exact ⟨_,_,_,.denied can,h.denied can⟩
  | true =>
    have fail : e.e64m2 = false ∨ d.cfg.vlen < 128 := by
      cases ty : e.e64m2 with
      | false => exact .inl rfl
      | true => exact .inr (Nat.lt_of_not_ge (fun le => bad ⟨can,ty,le⟩))
    obtain ⟨_,stop⟩ := h.rejected can fail
    exact ⟨_,_,_,.rejected can fail,stop⟩

/-- The complete first row runs to the next mixed boundary. The concrete
`initialized` result installs vl=4, e64m2, vstart=0 and the scalar guard
constants, and clears exactly the declared groups. -/
theorem Launch.setup (h : Launch p isa file d t) (ok : Capable e d) :
    let u := initialized (d.project t) p.groups.length
    Entry e 0 (d.project t) ∧
    Simd.VectorMixed.source (unpack 8 isa) 0 d.source = some (1,d.source.clear p.groups.length) ∧
    (∃ k, 0 < k ∧ Path (native e (code file (bytes t))) 0 (d.project t) (offset p.image 1) u k) ∧
    Ready u ∧ observe u = d.source.clear p.groups.length := by
  refine ⟨(h.entry_iff e).mpr ok,?_,?_,initialized_ready _ ok.vlen h.gp,?_⟩
  · rw [Simd.VectorMixed.source,h.first]; rfl
  · obtain ⟨_,payload,equal⟩ := h.payload
    obtain ⟨k,path⟩ := patch_path payload (head p) (groups p)
      (execute_init (s := d.project t) ok.writableVS ok.e64m2 ok.vlen p.declared.bank.2.1 _)
    rw [equal]
    refine ⟨k,path.positive (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide) _)),?_⟩
    rw [Simd.Relocation.offset_succ (head p),Simd.Relocation.Row.words,
      Simd.Relocation.Plan.patch_length]
    exact path
  · rw [← h.observation,observe,(initialized_frame _ _).1]; rfl

end Boot
end FormLang.Stage2.ProofVector
