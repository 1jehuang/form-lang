import FormLang.Stage2.HostedCompileEntryService
import FormLang.Stage2.HostedCompileSource
import FormLang.Stage2.HostedFileSource
import FormLang.Stage2.HostedFileService
import FormLang.Stage2.HostPortLower

/-! Lower both sides of the first dispatch against the same verified
image. The compiler stops at a source continuation, so its final PC is
an offset in the *whole* program, not the end of a separately lowered
prefix. These are checked ISA traces, not a physical call-stack or
filesystem guarantee. -/
namespace FormLang.Stage2.HostedCompile.Entry
open Isa (MSt)
open NamedScalar (view)
open NamedControl (Admitted)
open HostPort (Trace Fits)
open ProofInbox (Path Root)
open HostedFile (ReadReplies WriteReplies)

def fileStart (m regs : Nat → Nat) : MSt := ⟨regs,before m⟩

/-- The file slot starts on the command's `before` RAM and its returned
RAM is exactly the `after` of the sole event in the caller trace. -/
structure Traced (seed : Artifact.Bytes) (x : MSt) (path : Path) (r : Root)
    (regs : Nat → Nat) (rd : ReadReplies) (wr : WriteReplies) (y z : MSt) (es : List Event) : Prop where
  compilerAdmitted : Admitted source.raw program
  compilerInstalled : LinuxSeed.extract seed 23 = some program.code
  fileAdmitted : Admitted HostedFile.source.raw HostedFile.program
  fileInstalled : LinuxSeed.extract seed 20 = some HostedFile.program.code
  served : Served (view 23 x) path r (view 21 (fileStart x.mem regs)).regs rd wr (view 21 z) es
  compiler : Trace true program.code 0 x (NamedControl.offset B.entry B.after_80) y [event x.mem z.mem]
  result : view 23 y = resume (view 23 x) path r z.mem
  file : Trace true HostedFile.program.code 0 (fileStart x.mem regs) HostedFile.program.code.length z es
  packets : HostPort.Contract (fun _ => HostedFile.Allowed) es

private theorem lower_prefix {n : Nat} {p q : List (NamedControl.Cmd n)} {x : MSt}
    {t : NamedScalar.State n} {es : List Event} {code : List Isa.Instr}
    (steps : HostPort.SafePath p p (view n x) q t es)
    (lower : NamedControl.lower p = some code) (fits : Fits (view n x))
    (replies : HostPort.Replies es) :
    ∃ y, Trace true code 0 x (NamedControl.offset p q) y es ∧ view n y = t := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp lower
  obtain ⟨_,y,trace,out⟩ := steps.simulate valid ⟨[],rfl⟩ (s := x) rfl fits replies
  exact ⟨y,trace.cast (by simp [NamedControl.offset]) rfl,out⟩

variable {seed : Artifact.Bytes} {x : MSt} {path : Path} {r : Root}

/-- Preserve the same source execution and packet family, including the
one obtained from `mounted`. The file path derives the bound needed on
the reply to the compiler, even on a reporting failure. -/
theorem Served.lower {regs : Nat → Nat} {rd : ReadReplies} {wr : WriteReplies}
    {t : HostedFile.St} {es : List Event}
    (run : Served (view 23 x) path r (view 21 (fileStart x.mem regs)).regs rd wr t es)
    (verified : LinuxSeed.verify seed = true) (h : Input x.mem path r) (fits : Fits (view 23 x))
    (small : ∀ i < 21, regs i < 2^64) :
    ∃ y z, Traced seed x path r regs rd wr y z es ∧ view 21 z = t := by
  obtain ⟨admitted,get⟩ := verified_code verified
  obtain ⟨fileAdmit,fileGet⟩ := HostedFile.verified_code verified
  have path20 : HostPort.SafePath HostedFile.B.entry HostedFile.B.entry
      (view 21 (fileStart x.mem regs)) [] t es := run.file
  have fits20 : Fits (view 21 (fileStart x.mem regs)) :=
    ⟨fun i => small i.val i.isLt,before_bounded h fits.mem⟩
  have reply := (path20.fits fits20 run.post.returned.replies).mem
  have replies : HostPort.Replies [event x.mem t.mem] := by
    intro ev mem _
    cases List.mem_singleton.mp mem
    exact reply
  obtain ⟨y,caller,out⟩ := lower_prefix (x := x) run.compiler admitted.lowered fits replies
  obtain ⟨z,file,eq⟩ := path20.lower (s := fileStart x.mem regs) fileAdmit.lowered fits20
    run.post.returned.replies
  subst t
  exact ⟨y,z,⟨admitted,get,fileAdmit,fileGet,run,caller,out,file,run.post.contract⟩,rfl⟩

/-- No branch observations, preselected reply RAM or source/ISA runs are
inputs. Only reached file operations consume the supplied bounded packets. -/
theorem verified_root (verified : LinuxSeed.verify seed = true) (x : MSt)
    (h : Input x.mem path r) (fits : Fits (view 23 x)) (regs : Nat → Nat)
    (small : ∀ i < 21, regs i < 2^64) (rd : ReadReplies) (wr : WriteReplies) :
    ∃ y z es, Traced seed x path r regs rd wr y z es := by
  obtain ⟨t,es,run⟩ := serve_root (view 23 x) h (view 21 (fileStart x.mem regs)).regs rd wr
  obtain ⟨y,z,both,_⟩ := run.lower verified h fits small
  exact ⟨y,z,es,both⟩

end FormLang.Stage2.HostedCompile.Entry
