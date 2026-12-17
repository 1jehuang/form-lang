import FormLang.Stage2.HostedFile
import FormLang.Stage2.ProofFileEvents
import FormLang.Stage2.ProofHostArena
import FormLang.Stage2.HostedFileEgressReplies

/-!
# Slot 20 from raw arguments to the observed install bit

The caller supplies the initial host RAM and bounded response packets, not
a post-state, trace, flag, stage name or service outcome. Invalid paths do
not need any kernel packet correspondence. For reached publication, use
the same metadata plan and post-readback window as the physical file model.
-/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes)
open HostPort (Window Stack Mapped Steps Entry Event)
open HostedFile (Mem St ReadReplies WriteReplies Post Caller)
open LinuxSeed (address imageBase)
open LinuxExec (State returnIP)
open HostPath (Parts)

variable {seed file : Bytes} {w : Window} {x y : State} {m : Mem} {s : St} {a : Parts}
  {rd : ReadReplies} {wr : WriteReplies} {es : List Event}

open HostedFile.Egress (canonical Packets)
open Egress (Output)

/-- A complete native caller for any mapped request, including all
malformed inputs, short transfers and file service failures. -/
theorem execute (ok : LinuxSeed.verify seed = true) (stack : Stack w) (entry : Entry w x)
    (mapped : Mapped w x.mem m) (rd : ReadReplies) (wr : WriteReplies) :
    ∃ s es y, Native seed w x m rd wr s es y := by
  obtain ⟨s,es,path,post⟩ := HostedFile.run _ (fits entry mapped) rd wr
  exact ⟨s,es,lift ok stack entry mapped path post⟩

theorem live (ok : LinuxSeed.verify seed = true) (stack : Stack w) (entry : Entry w x)
    (rd : ReadReplies) (wr : WriteReplies) : ∃ s es y, Native seed w x (mem w x) rd wr s es y :=
  execute ok stack entry (fun _ _ => rfl) rd wr

theorem possible (ok : LinuxSeed.verify seed = true) (rd : ReadReplies) (wr : WriteReplies) :
    (∃ w x s es y, Native seed w x m rd wr s es y) ↔ HostPort.Bounded m := by
  constructor
  · rintro ⟨_,_,_,_,_,r⟩; exact r.start.bounded
  intro small
  obtain ⟨x,frame⟩ := Port.representable.mpr small
  exact ⟨_,x,execute ok frame.stack frame.entry frame.mapped rd wr⟩

variable {j : Output} {n : Nat} {r : HostFile.Request} {after : Bool × HostPath.Files}

/-- Admission is measured on the actual readback window including its
padding cell. No equal-status hypothesis occurs in the premises. -/
theorem Native.issued (run : Native seed w x (j.raw m) rd wr s es y)
    (cand : HostFile.candidate m n = some file) (ready : j.Ready seed m file)
    (sent : Egress.Issued j seed m file r a after) (pk : Packets j.packets file wr) :
    mem w y 50005 = 1 ↔ after.1 = true := by
  have mode : j.raw m 50000 = 3 := (Egress.header cand j.buf j.ptr).1
  rw [run.write_pass sent.ready,mode,pk.issued_ready cand ready sent]

theorem Native.outcome (run : Native seed w x (j.raw m) rd wr s es y)
    (cand : HostFile.candidate m n = some file) (ready : j.Ready seed m file)
    (out : Egress.Outcome j seed m file r after)
    (packets : ∀ a, j.scanned m = some a → Packets j.packets file wr) :
    mem w y 50005 = 1 ↔ after.1 = true := by
  cases out with
  | invalid _ no =>
    have mode : j.raw m 50000 = 3 := (Egress.header cand j.buf j.ptr).1
    exact iff_of_false (run.unprepared (by omega) no) Bool.false_ne_true
  | issued sent => exact run.issued cand ready sent (packets _ sent.scanned)

def Fits (j : Output) (m : Mem) (file : Bytes) :=
  HostPort.Bounded (j.raw m) ∧ ∀ a, j.scanned m = some a → HostedFile.Egress.Fits j.packets file

/-- No input operation is reached on an artifact write. Keep the read
responses arbitrary. The putative successful outcome is never an input. -/
theorem write (ok : LinuxSeed.verify seed = true) (cand : HostFile.candidate m n = some file)
    (ready : j.Ready seed m file) (small : Fits j m file) (rd : ReadReplies)
    (check : r.check file = true) (ref : HostFile.referenceOK r.ref file = true) :
    ∃ w x s es y after, Native seed w x (j.raw m) rd (canonical j) s es y ∧
      Egress.Outcome j seed m file r after ∧ (mem w y 50005 = 1 ↔ after.1 = true) := by
  obtain ⟨w,x,s,es,y,ran⟩ := (possible ok rd (canonical j)).mpr small.1
  obtain ⟨after,out⟩ := Egress.output ok check ref cand ready
  exact ⟨w,x,s,es,y,after,ran,out,ran.outcome cand ready out fun a found => (small.2 a found).packets⟩

end FormLang.Stage2.ProofGate.FileSlot
