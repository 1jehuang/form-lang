import FormLang.Architecture.ServiceResidentIssueHandoff
import FormLang.Architecture.ServiceResidentIssueChain
import FormLang.Architecture.ServiceResidentIssueRead
import FormLang.Architecture.ServiceResidentIssueDecision
import FormLang.Architecture.ServiceResidentIssueSweeps

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KResident (Entry)

/-- The parser either jumps to the common error block or falls directly
into ticket reconstruction. Malformed frames never access the spill cells. -/
def beginAt (y : XSt) (e : Entry) : S := ⟨if e.frame.decode.isNone then 0x11e805 else 0x11e63a,y⟩
def current (x : XSt) (e : Entry) := account bankLayout x e.frame.owner
def choice (x : XSt) (e : Entry) := Admission.choose x e.frame.owner
def ticks (x : XSt) (e : Entry) := charge (current x e) e.frame.decode
def backing (x : XSt) (e : Entry) :=
  if e.frame.decode.isNone then x.m.mem else spill x.m.mem e.frame.owner

def elapsed (x : XSt) (e : Entry) := 17 + Packet.charge e.frame + ticks x e

/-- Admission on the very machine that cleared the flag (x), parsed the
packet (y), then reached guest staging or an early response (w). -/
structure Execution (x : XSt) (e : Entry) (y w : XSt) : Prop where
  parsed : Packet.Checked x y e
  path : Trail e.frame.owner (ticks x e) (beginAt y e) ⟨target (choice x e),w⟩
  mem : w.m.mem = writes (backing x e) e.frame.owner (current x e) (choice x e)
  result : Reply w (current x e) (choice x e)
  paid : ∀ q, choice x e = .run q → w.r 1 = data e.frame.owner ∧ w.r 9 = 0 ∧
    ∃ v, Trail e.frame.owner (ticks x e - 1) (beginAt y e) ⟨0x11e6c4,v⟩ ∧
      v.m.mem = X86.upd (backing x e) (0x11b800+16*e.frame.owner) ((current x e).epoch+1) ∧
      Trail e.frame.owner 1 ⟨0x11e6c4,v⟩ ⟨0x11e6cb,w⟩

theorem Execution.run {x e y w z} (a : Execution x e y w) (g : Gate.Accepted z x e.frame.owner) :
    drive (elapsed x e) (Gate.entry z) = some ⟨target (choice x e),w⟩ := by
  rw [elapsed,drive_add,chain a.parsed g]
  exact a.path.drive

#print axioms Execution.run

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
