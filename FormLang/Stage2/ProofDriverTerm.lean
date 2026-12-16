import FormLang.Stage2.ProofDriver
import FormLang.Stage2.TermGuestSource

/-! Bridge from the actual checker returns (including slot 11) to slot
21. `TermReturn` isolates the slot-11 theorem. It is a statement about a
single no-port guest and makes no reference to job lists, source parsing,
caller verdicts, the proof gate, or successful execution of other jobs. -/
namespace FormLang.Stage2.ProofDriver
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (Entry view Steps returnIP)

/-- Exact input and output RAM of each reached call, from CALL entry to
RET. The only arithmetic safety cut is on the named term program. -/
def Executed (bs : Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j, Called h io j → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (restore h (frame h io j)) ∧
    (j.kind = 3 → Backend.Rv64.ReachableSafe TermGuest.program.code guestWords 0 (view w x)) ∧
    address bs (parser j.kind + 1) = some (imageBase + start) ∧
    Steps bs w.env start x returnIP y n ∧ Same (checked h io j) (view w y).mem

/-- Type of the positive slot-11 return theorem. Only the guest itself has
an accepted operational trace here, not the surrounding caller. -/
abbrev TermReturn : Prop :=
  ∀ {bs : Bytes} {w : LinuxExec.Window} {x : LinuxExec.State} {start n : Nat} {y : LinuxExec.State},
    verify bs = true → Entry w x →
    Backend.Rv64.ReachableSafe TermGuest.program.code guestWords 0 (view w x) →
    address bs 11 = some (imageBase+start) → Steps bs w.env start x returnIP y n →
    (view w y).mem 524287 = 1 → ∃ u left, TermHeap.Accept (view w x).mem u left ∧
      (view w y).mem 524286 = u.mem 524286 ∧ ∀ a, a < guestWords → (view w y).mem a = u.mem a

variable {bs : Bytes} {h : RAM} {io : Ports}

/-- The address is read from the parser/checker pair in the actual job.
Even a shorter successful commit prefix cannot change the RAM that the
caller uses to decide the count guard. -/
theorem Executed.toReturned (calls : Executed bs h io) (verified : verify bs = true)
    (accept : TermReturn) : Returned bs h io := by
  constructor
  · intro j reached _
    obtain ⟨w,x,start,n,y,entry,same,_,addr,steps,out⟩ := calls j reached
    exact ⟨w,x,entry,same,start,n,y,addr,steps,(out _ (by decide)).symm⟩
  · intro j reached term flag
    obtain ⟨w,x,start,n,y,entry,same,safe,addr,steps,out⟩ := calls j reached
    rw [term] at addr
    obtain ⟨u,left,path,_,agrees⟩ := accept verified entry (safe term) addr steps
      ((out _ (by decide)).symm.trans flag)
    exact ⟨_,u,left,same,path,fun a hi => (out a hi).trans (agrees a hi)⟩

end FormLang.Stage2.ProofDriver
