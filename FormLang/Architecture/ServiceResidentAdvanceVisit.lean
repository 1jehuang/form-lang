import FormLang.Architecture.ServiceResidentAdvanceClock
import FormLang.Architecture.ServiceResidentAdvanceContinue
import FormLang.Architecture.ServiceResidentAdvancePosition
import FormLang.Architecture.ServiceResidentAdvanceDrained
import FormLang.Architecture.ServiceResidentAdvanceNext
import FormLang.Architecture.ServiceResidentAdvanceProtect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- One occurrence in the approved schedule, at its reached publication.
The slot supplies absolute cursors; it is not found by owner lookup. -/
structure Visit (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (x : XSt) (e : Entry) (c : Call) (gs : List Entry) (a : Transmit.Slot)
    (v : XSt) (bank : Sys.KService.Bank) (fs : List Sys.KServiceSession.Frame)
    (t : Transmit.S) (n : Nat) (z : Echo.S) : Prop where
  receipt : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z
  anchor : Refusal.Anchor origin x
  ticket : Ticket x e c gs

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

/-- Successful local tapes may change both poll counts. The acknowledged
CPU, paid issue, input index, prior output and first poll must still match. -/
def Visit.Linked (_r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) (price : Nat) (s : Echo.S) :=
  ∃ st' d' j' ops', ∃ a' : Transmit.Slot, ∃ t' n',
    a'.before = a.before ∧ a'.first = a.first ∧ price = a'.cost+n' ∧
    Echo.Receipt ram f nonce st' d' j' ops' x e a' v bank fs t' n' s

inductive Cycle (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) (u w : Status) : Nat → Phase → Prop where
  | accepted {price s y} :
      Refusal.Exchange origin v u w a.first (Echo.cursor a) a.out price (.ack s) →
      r.Linked price s → Passage origin x e c gs s y →
      Cycle r u w (price+ticks c gs) (.scan s (finish gs y))
  | refused {price base wipe} :
      Refusal.Exchange origin v u w a.first (Echo.cursor a) a.out price (.post (.scrub base wipe)) →
      Cycle r u w price (.wire (.post (.scrub base wipe)))

theorem Visit.armed (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) : Refusal.Armed origin v :=
  Refusal.publication r.anchor r.receipt.sent.origin

theorem Visit.scheduled (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) :
    ∃ y, Passage origin x e c gs z y ∧ Cycle r st d (a.cost+n+ticks c gs) (.scan z (finish gs y)) := by
  obtain ⟨y,h⟩ := proceed r.receipt r.anchor r.ticket
  exact ⟨y,h,.accepted (Refusal.receipt r.receipt origin)
    ⟨st,d,j,ops,a,t,n,rfl,rfl,rfl,r.receipt⟩ h⟩

#print axioms Cycle
#print axioms Visit.armed
#print axioms Visit.scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
