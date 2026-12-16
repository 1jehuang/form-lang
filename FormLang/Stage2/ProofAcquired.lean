import FormLang.Stage2.ProofAcquiredFailure
import FormLang.Stage2.ProofX86

/-! From the metadata packets of the `.form` closure to compiler slot 7 of
the same seed. `Entry` is the caller cut *before* staging. `setup` places
the selected Sys text and its terminator, not the whole unprocessed root.
The proofs do not execute the caller between input commands, the resolver
and module control program, the staging loop or the publication service.
No equality of their independent mappings or intermediate states is assumed. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofInbox ProofSource
open LinuxExec (State Window)

variable {seed bs : Bytes} {e : Metadata.Inputs} {world : Directory}
  {files : Files} {cs : List Nat} {p : Plan} {t : Transcript} {w : Window} {x : State}

/-- Bind the fixed command-4 decoder used in the original traces and the
compiler records to the bytes verified for each `InputPayload`. -/
theorem Acquired.images (a : Acquired seed e world files cs) :
    LinuxSeed.portImage seed = some LinuxPort.code ∧
    LinuxSeed.extract seed 7 = some NativeBootstrap.seedCode := by
  obtain ⟨_,_,decoded⟩ := LinuxSeed.verify_iff.mp a.verified
  exact ⟨(LinuxSeed.verified_slots a.verified decoded).2.2.1.port,
    (LinuxSeed.verified_programs a.verified).1⟩

theorem Acquired.regular_launch (a : Acquired seed e world files cs) :
    launch seed (regular world) e.path = some (files,cs) :=
  launch_iff.mpr ⟨a.verified,a.ideal,a.selection⟩

/-- Having acquired the closure, replacing the observations by the stable
directory changes neither the receipt nor any file-service effect. This
includes stale RAM, false evidence, and service failures after staging. -/
theorem Acquired.agree (a : Acquired seed e world files cs) (t : Transcript) :
    (∀ bs, receipt seed (observations e.env) e.path t bs = receipt seed (regular world) e.path t bs) ∧
    ∀ cells dir req, attempt seed (observations e.env) e.path cells t dir req =
      attempt seed (regular world) e.path cells t dir req := by
  constructor
  · intro bs; rw [receipt,receipt,a.loaded,a.ideal]
  · intro cells dir req; rw [attempted a.started,attempted a.regular_launch]

/-- Sufficient conditions mention the regular closure and raw readiness,
not a successful actual load, loaded compiler memory or a receipt. -/
theorem acquire_x86 (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (domain : Ordinary seed (observations e.env) e.path) (verified : LinuxSeed.verify seed = true)
    (ideal : load (regular world) e.path = some files) (ready : PacketsReady e world)
    (src : From true files p) (input : Selected p cs) (entry : LinuxExec.Entry w x) :
    ∃ y, Acquired seed e world files cs ∧ XResult seed (observations e.env) e.path files cs w x y := by
  have started := (acquire_iff h maps).mpr ⟨verified,ideal,ready,p,src,input⟩
  obtain ⟨y,result⟩ := launch_x86 domain started entry
  exact ⟨y,acquire h maps started,result⟩

/-- Without any proposed files, plan or selected text. Ordinary lowering
coverage may be discharged on the directory alone. Once dispatched the
same return serves all transcripts and requests, even on frontend rejection. -/
theorem dispatch_x86 (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (domain : Ordinary seed (regular world) e.path) (entry : LinuxExec.Entry w x) :
    Blocked seed e ∨ ∃ files cs y, Acquired seed e world files cs ∧
      XResult seed (observations e.env) e.path files cs w x y := by
  cases started : launch seed (observations e.env) e.path with
  | none => exact .inl (blocked started)
  | some job =>
    obtain ⟨fs,text⟩ := job
    have actual : Ordinary seed (observations e.env) e.path := by
      intro _ _ _ _ launched
      exact domain (acquire h maps launched).regular_launch
    obtain ⟨y,result⟩ := launch_x86 actual started entry
    exact .inr ⟨fs,text,y,acquire h maps started,result⟩

/-- An independently checked receipt supplies ordinary coverage. Neither
the output bytes in RAM nor the compiler steps are a premise. -/
theorem acquire_receipt_x86 (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (pass : receipt seed (observations e.env) e.path t bs = true) (entry : LinuxExec.Entry w x) :
    ∃ files cs y, Acquired seed e world files cs ∧
      XResult seed (observations e.env) e.path files cs w x y := by
  obtain ⟨files,cs,started,_⟩ := receipt_launch pass
  obtain ⟨y,result⟩ := launch_x86 (receipt_domain pass) started entry
  exact ⟨files,cs,y,acquire h maps started,result⟩

/-- A regular-directory receipt plus readiness suffices to recover its
exact candidate on the returned physical window of the actual execution. -/
theorem acquire_regular_x86 (h : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (pass : receipt seed (regular world) e.path t bs = true) (ready : PacketsReady e world)
    (entry : LinuxExec.Entry w x) :
    ∃ files cs y, Acquired seed e world files cs ∧
      XResult seed (observations e.env) e.path files cs w x y ∧
      HostFile.candidate (LinuxExec.view w y).mem cs.length = some bs := by
  have actual := (acquire_receipt_iff h maps).mpr ⟨pass,ready⟩
  obtain ⟨files,cs,y,a,result⟩ := acquire_receipt_x86 h maps actual entry
  exact ⟨files,cs,y,a,result,(result.compiled t bs actual).1⟩

end FormLang.Stage2.ProofGate
