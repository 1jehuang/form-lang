import FormLang.Architecture.ServiceResidentTrafficOrder
import FormLang.Architecture.ServiceResidentAbortStop

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- The projected traffic prefix leaves exactly the rounds for any continuation. -/
def Boundary (h : Header) (bs : List Batch) (s : State) (front : List Traffic.Op) : Prop :=
  ∀ more : List Batch, Traffic.schedule h (bs ++ more) = front ++ Traffic.rounds h s more

theorem init (h : Header) : Boundary h [] h.start (Traffic.startup h) := by
  intro more
  rfl

theorem Boundary.next {h bs s front} (c : Boundary h bs s front) (b : Batch) :
    Boundary h (bs ++ [b]) (play s b).after (front ++ Traffic.turn h s b) := by
  intro more
  rw [List.append_assoc, c, List.append_assoc]
  rfl

theorem Boundary.close {h bs s front} (c : Boundary h bs s front) :
    Traffic.schedule h bs = front ++ Abort.drain s := by
  rw [← List.append_nil bs, c]
  rfl

theorem room {h s b n} (ok : Batch.Valid h s b) (room : s.count + 16*(n+1) < 2^64) :
    (play s b).after.count + 16*n < 2^64 := by
  have sub : (b.packets.map Prod.fst).Sublist (List.range 16) := by
    rw [ok.ids]
    exact List.filter_sublist
  have width : (play s b).entries.length = b.packets.length := by
    simpa [Batch.submitted] using ok.permutation.length_eq
  have bound : b.packets.length ≤ 16 := by simpa using sub.length_le
  rw [(play_history s b).numbers.1, width]
  omega

#print axioms Boundary
#print axioms init
#print axioms Boundary.next
#print axioms Boundary.close
#print axioms room

end FormLang.Architecture.ServiceResident.Raw
