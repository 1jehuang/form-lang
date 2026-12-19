import FormLang.Stage2.HostPortLower
import FormLang.Stage2.HostPortMachine
import FormLang.Stage2.HostedFileSource
import FormLang.Stage2.HostedProofSource

/-!
# Verified Linux host slots, from named cursors to the outer RET

No successful lowering, register-fit invariant, relocated jump, machine
trace, or observed result is an input at the two concrete call sites.
Source identity and admission follow from the checked ELF. The supplied
path certifies the actual loads, stores and additions it reaches. The
chronological contract specifies the external services that return, not
an execution of their bodies. The host stack and RX/data environment are
those of `LinuxExec` with one additional private CALL slot.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (State returnIP)

variable {bs : Bytes} {w : Window} {x : State} {id n : Nat} {h : Nat → Nat}
  {service : Service} {es : List Event}

theorem Rel.fits {s initial} (rel : Rel w initial s x) (homes : n ≤ 26) : Fits (NamedScalar.view n s) :=
  ⟨fun r => rel.localRel.word (r := r.val) (by omega),rel.ram.bounded⟩

/-- The data beyond the translated arena need not agree with any physical
view. All scratch register and addition bounds are obtained from lowering
and the mapped initial state, using boundedness of each actual response. -/
theorem verified_named_of_mapped {p : NamedControl.Program} {src : NamedParse.Bytes}
    {out : NamedScalar.State p.names.length}
    {stage : LinuxSeed.Stage} (ok : stage.verify bs = true) (host : 20 ≤ id)
    (source : NamedControl.Admitted src p ∧ extract bs id = some p.code)
    (stack : Stack w) (entry : Entry w x) (ram : Mapped w x.mem h)
    (path : SafePath p.body p.body ⟨(NamedScalar.view p.names.length (view w x)).regs,h⟩ [] out es)
    (contract : Contract service es) :
    ∃ start y, address bs id = some (imageBase+start) ∧
      Steps bs w service [] start x returnIP y es ∧ Returned w x out y := by
  let s := {view w x with mem := h}
  have rel : Rel w x s x := ⟨entry,fun _ _ => rfl,ram,fun _ _ => rfl,fun _ _ => rfl⟩
  change SafePath p.body p.body (NamedScalar.view p.names.length s) [] out es at path
  have homes := source.1.valid.homes
  obtain ⟨t,trace,result⟩ := path.lower source.1.lowered (rel.fits homes) contract.replies
  obtain ⟨start,g⟩ := installed_at ok host source.2
  obtain ⟨y,run,last⟩ := g.finish stack entry rel trace contract homes result
  exact ⟨start,y,g.address,run,last⟩

theorem verified_file_of_mapped {out : HostedFile.St}
    (ok : verify bs = true) (stack : Stack w) (entry : Entry w x) (ram : Mapped w x.mem h)
    (path : SafePath HostedFile.B.entry HostedFile.B.entry
      ⟨(NamedScalar.view 21 (view w x)).regs,h⟩ [] out es)
    (contract : Contract service es) :
    ∃ start y, address bs 20 = some (imageBase+start) ∧
      Steps bs w service [] start x returnIP y es ∧ Returned w x out y :=
  verified_named_of_mapped ok (by decide) (HostedFile.verified_code ok) stack entry ram path contract

theorem verified_proof_of_mapped {out : HostedProof.St}
    (ok : verify bs = true) (stack : Stack w) (entry : Entry w x) (ram : Mapped w x.mem h)
    (path : SafePath HostedProof.B.entry HostedProof.B.entry
      ⟨(NamedScalar.view 22 (view w x)).regs,h⟩ [] out es)
    (contract : Contract service es) :
    ∃ start y, address bs 21 = some (imageBase+start) ∧
      Steps bs w service [] start x returnIP y es ∧ Returned w x out y :=
  verified_named_of_mapped ok (by decide) (HostedProof.verified_code ok) stack entry ram path contract

theorem verified_file {out : HostedFile.St} (ok : verify bs = true) (stack : Stack w) (entry : Entry w x)
    (path : SafePath HostedFile.B.entry HostedFile.B.entry (NamedScalar.view 21 (view w x)) [] out es)
    (contract : Contract service es) :
    ∃ start y, address bs 20 = some (imageBase+start) ∧
      Steps bs w service [] start x returnIP y es ∧ Returned w x out y :=
  verified_file_of_mapped (h := (view w x).mem) ok stack entry (fun _ _ => rfl) path contract

theorem verified_proof {out : HostedProof.St} (ok : verify bs = true) (stack : Stack w) (entry : Entry w x)
    (path : SafePath HostedProof.B.entry HostedProof.B.entry (NamedScalar.view 22 (view w x)) [] out es)
    (contract : Contract service es) :
    ∃ start y, address bs 21 = some (imageBase+start) ∧
      Steps bs w service [] start x returnIP y es ∧ Returned w x out y :=
  verified_proof_of_mapped (h := (view w x).mem) ok stack entry (fun _ _ => rfl) path contract

end FormLang.Stage2.HostPort
