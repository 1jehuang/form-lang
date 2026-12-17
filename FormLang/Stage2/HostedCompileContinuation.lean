import FormLang.Stage2.HostedCompileAttempt

/-! The two resumable slot 9 outcomes. On a batch the serial cursor spans
all names, not just the next one. The closed case reuses precisely that
window as the two-section input to the normalizer. -/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}

open ProofImports (run_iff publish Resolved)

structure Closed (s : St) (imp root : Cells) : Prop extends Normalize.Input s imp root where
  image : s.regs R.image = 18874368
  ext : s.regs R.ext ≠ 0
  internal : s.mem 131 = 0
  clear : s.mem 8500000 = 0

theorem Attempt.accept (h : Attempt seed q r files s t es) (res : Resolved true files imp root) :
    Run B.resolve s B.resolved t es ∧ Closed t imp root := by
  have shape : answer files = (0,Normalize.span imp root) := by rw [answer,run_iff.mpr res]; rfl
  have code := h.status
  have len := h.count
  have room := h.boundSize
  have data := h.payload
  rw [shape] at code len room data
  exact ⟨h.path.thenSilent (success code),⟨h.base,h.serial,h.budget,h.kind,len,h.mode,room,data⟩,
    h.image,h.ext,h.internal,h.clear⟩

theorem nonempty (more : List File) (ne : more ≠ []) : 0 < (wire (stems more)).length := by
  cases more with
  | nil => contradiction
  | cons f fs => simp [ProofInbox.wire,stems]; omega

private theorem keep (h : Held t q r files) : Held (asking t) q r files := by
  suffices fixed : Fixed (asking t) q r from ⟨fixed,h.data,h.free,h.left⟩
  refine h.toFixed.keep ?_ (fun _ _ => rfl)
  intro a ok
  have dif : a ≠ R.last ∧ a ≠ R.start := by
    constructor <;> rintro rfl <;> revert ok <;> unfold live <;> decide
  simp only [asking,setReg,HostPort.setReg,ite_eq_right dif.1,ite_eq_right dif.2]

theorem Attempt.ask (h : Attempt seed q r files s t es) (b : Batch obs r.dir files more) :
    Run B.resolve s B.request (asking t) es ∧ Queue (asking t) q r files more := by
  have shape : answer files = (1,wire (stems more)) := by rw [answer,b.requested]; rfl
  have code := h.status
  have len := h.count
  have data := h.payload
  rw [shape] at code len data
  change t.regs R.w = (wire (stems more)).length at len
  have start := h.serial
  have lo := nonempty more b.fresh.1
  have hi := b.width
  have go := begin_batch h.kind start h.budget (by omega) (by omega)
  refine ⟨h.path.thenSilent ((retry code).thenSilent go),keep h.toHeld,?_,?_,?_,?_⟩
  · exact Nat.le_of_eq start.symm
  · exact congrArg (t.regs R.serial + ·) len.symm
  · change t.regs R.serial + t.regs R.w ≤ _
    omega
  · change At t.mem (t.regs R.serial) _
    rw [start]
    exact data

/-- Every non-retry error runs straight to halt with no further command.
In particular status five leaves the preexisting diagnostic 26 intact. -/
theorem Attempt.reject (h : Attempt seed q r files s t es) (bad : 2 ≤ (answer files).1) :
    Run B.resolve s B.halt (failure t) es ∧
    (failure t).mem 75 = (if (answer files).1 > 4 then 26 else 21 + (answer files).1) ∧
    (failure t).mem 75 ≠ 0 := by
  have code := h.status
  have diag : (failure t).mem 75 = (if (answer files).1 > 4 then 26 else 21 + (answer files).1) := by
    rw [failure,code]
    split
    · exact h.oldError
    · rfl
  exact ⟨h.path.thenSilent (failed (by omega)),diag,by rw [diag]; split <;> omega⟩

end Resolve
end FormLang.Stage2.HostedCompile
