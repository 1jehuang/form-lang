import FormLang.Architecture.ServiceResidentPacketChecked
import FormLang.Architecture.ServiceResidentPacketOccurrence
import FormLang.Architecture.ServiceResidentPacketRepeated
import FormLang.Architecture.ServiceResidentPacketAggregate
import FormLang.Architecture.ServiceResidentPacketRestore
import FormLang.Architecture.ServiceResidentPacketAttach

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- At the exact position of a scheduler hit the reached CPU supports both
views. Later entries may have the same owner, so this is not a set. -/
def Validated (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt) (e : Entry) : Prop :=
  Origin ram f nonce x e ∧ ∃ y, Checked x y e

structure History (ram : Bytes) (f : Controller.Inputs) (h : Header) (bs : List Batch)
    (es : List Entry) (u : State) (z : XSt) : Prop where
  entries : ∃ xs, Each (Validated ram f h.nonce) es xs
  cost : ∃ rs, Rounds (Sys.Kernel.rec 15) (bs.map Batch.mask) rs (Sys.Kernel.rec u.cursor) ∧
    (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) ∧
    350*bs.length ≤ Gate.price rs + bill es ∧ Gate.price rs + bill es ≤ 1607*bs.length
  code : Code z.m.mem

theorem history {ram f h y b bs es u z k} (g : Gate.Across ram f h y b bs es u z k)
    (c : Code y.m.mem) : History ram f h (b::bs) es u z := by
  have total := aggregate g
  obtain ⟨r,rs,mid,j,l,tail,_,entries,_,hits,rest,_⟩ := g
  obtain ⟨⟨xs,first⟩,midCode⟩ := schedule hits c
  obtain ⟨⟨ys,later⟩,keep⟩ := following rest midCode
  refine ⟨⟨xs++ys,?_⟩,total,keep⟩
  rw [entries]
  exact (first.append later).map fun _ _ a => ⟨a,a.checked⟩

#print axioms Validated
#print axioms History
#print axioms history

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
