import FormLang.Stage2.ProofScalar
import FormLang.Stage2.ProofInbox
import FormLang.Stage2.LinuxSeedSource

/-! Source, seed, proof and artifact receipt for the scalar path. The
external evidence consists of byte observations and proof frames. Not an
assumption that the Linux CLI executed this replay, that the OS supplied
truthful observations, or that the initial checkout is authentic. -/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun ProofSource
open ProofInbox (Observations Path)

variable {files : Files} {p : Plan} {cs : List Nat} {ast : Stmt} {xs : List RInstr}
  {t : Transcript} {seed bytes other : Artifact.Bytes} {obs : Observations} {path : Path}

/-- Stale or unsupported bytes, including two complete but different
ELFs, cannot both be justified by the same module closure. The frames need
not be the same: proof erasure is a consequence of source selection. -/
theorem verify_unique {u : Transcript} (a : verify files t bytes = true)
    (b : verify files u other = true) : bytes = other := by
  obtain ⟨_,_,_,_,x⟩ := verify_iff.mp a
  obtain ⟨_,_,_,_,y⟩ := verify_iff.mp b
  cases x.source.unique y.source
  cases x.input.unique y.input
  cases Option.some.inj (x.parsed.symm.trans y.parsed)
  cases Except.ok.inj (x.lower.symm.trans y.lower)
  exact x.exact.symm.trans y.exact

def receipt (seed : Artifact.Bytes) (obs : Observations) (path : Path) (t : Transcript)
    (bytes : Artifact.Bytes) : Bool :=
  LinuxSeed.verify seed && (ProofInbox.load obs path).any (fun files => verify files t bytes)

theorem checks : receipt seed obs path t bytes = true ↔
    LinuxSeed.verify seed = true ∧
    ∃ fs, ProofInbox.load obs path = some fs ∧ verify fs t bytes = true := by
  rw [receipt,Bool.and_eq_true]
  cases ProofInbox.load obs path <;> simp

theorem receipt_iff : receipt seed obs path t bytes = true ↔
    (∃ b, LinuxSeed.Shipped b ∧ LinuxSeed.decode seed = some b) ∧
      ∃ files, ProofInbox.load obs path = some files ∧
        ∃ p cs ast xs, Verified files t bytes p cs ast xs := by
  simp only [checks,LinuxSeed.verify_iff,verify_iff]

theorem receipt_unique {seed' u} (a : receipt seed obs path t bytes = true)
    (b : receipt seed' obs path u other = true) : seed = seed' ∧ bytes = other := by
  obtain ⟨s,_,reads,x⟩ := checks.mp a
  obtain ⟨r,_,same,y⟩ := checks.mp b
  cases Option.some.inj (reads.symm.trans same)
  exact ⟨Option.some.inj ((beq_iff_eq.mp s).symm.trans (beq_iff_eq.mp r)),verify_unique x y⟩

/-- A single regular-file view supplies every byte, including the .form
root under the actual requested pathname. No caller-supplied module list
or assumed import graph occurs at this interface. -/
structure Inputs (world : Path → Option Artifact.Bytes) (path : Path) (files : Files) : Prop where
  observed : ∃ r src more, ProofInbox.Root.Valid path r ∧
    files = (Artifact.codes r.stem,src) :: more ∧
    ∀ f ∈ files, (world (ProofInbox.sibling r.dir f.1)).map Artifact.codes = some f.2
  root : ∃ stem body more, files = (stem,Artifact.codes body) :: more ∧ world path = some body

private theorem inputs {world} (stable : ProofInbox.Stable obs world)
    (reads : ProofInbox.load obs path = some files) : Inputs world path files := by
  have observed := ProofInbox.load_directory stable reads
  refine ⟨observed,?_⟩
  obtain ⟨r,src,more,root,rfl,all⟩ := observed
  have first := all (Artifact.codes r.stem,src) (.head _)
  have stem : (Artifact.codes r.stem).map Nat.toUInt8 = r.stem := by
    simp [Artifact.codes,List.map_map,Function.comp_def]
  simp only [ProofInbox.sibling,stem,←root.raw] at first
  obtain ⟨body,file,rfl⟩ := Option.map_eq_some_iff.mp first
  exact ⟨_,body,more,rfl,file⟩

/-- The seed's actual extracted slot 7 is lowered to the compiler that
executes. The source-to-record correspondence of every other slot and the
command-4 bytes are obtained from the same verified seed. The consumer
receives the requested directory entry on successful installation. -/
theorem receipt_live {world hw} (pass : receipt seed obs path t bytes = true)
    (stable : ProofInbox.Stable obs world) (counter : Nat) (allowed : Reliable hw) :
    LinuxSeed.portImage seed = some LinuxPort.code ∧
    LinuxSeed.extract seed 15 = some (compile AffineGuest.program) ∧
    ∃ files p cs ast xs data compiler img v n b final,
      ProofInbox.load obs path = some files ∧ Inputs world path files ∧ Verified files t bytes p cs ast xs ∧
      Artifact.codes data = cs ∧ LinuxSeed.extract seed 7 = some compiler ∧ image compiler = .ok img ∧
      Live hw (elf img).data.toList cs (snapshot (Artifact.framed data)) counter 5554 n v b final ∧
      Corresponds final v ∧ NativeFileProtocol.extract (ramCells final) cs.length = some bytes ∧
      Application ast bytes ∧ Runnable ast bytes ∧
      ∀ dir req, Outcome true files p ast xs (ramCells final) cs.length t dir req ∧
        let result := publish true files t dir req (ramCells final) cs.length
        (result.1 = true ↔ HostFile.Accepted dir req bytes) ∧
          result.2 req.name = if result.1 then some bytes else dir req.name := by
  obtain ⟨⟨bundle,shipped,decode⟩,fs,reads,spec⟩ := receipt_iff.mp pass
  have seedOK := LinuxSeed.verify_iff.mpr ⟨bundle,shipped,decode⟩
  obtain ⟨slot,affine,_⟩ := LinuxSeed.verified_programs seedOK
  have port := (LinuxSeed.verified_slots seedOK decode).2.2.1.port
  obtain ⟨p,cs,ast,xs,data,img,v,n,b,final,h,codes,exec,live,rel,out,rest⟩ :=
    verify_live (verify_iff.mpr spec) counter allowed
  exact ⟨port,affine,fs,p,cs,ast,xs,data,seedCode,img,v,n,b,final,reads,inputs stable reads,h,codes,
    slot,exec.seed,live,rel,out,rest⟩

end FormLang.Stage2.ProofGate
