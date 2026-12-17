import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem Field.length (w : Field) (n : Nat) : (w.bytes n).length = w.size := by
  cases w with
  | banner => rw [Field.bytes, Field.size]; decide +kernel
  | count => exact Sys.KResident.putLE_length 8 n

theorem Content.byte {m n} (a : Content m n) (w : Field) {k : Nat} (lt : k < w.size) :
    Prime.image m (w.base+k) = ((w.bytes n)[k]?).getD 0 := by
  cases w with
  | banner =>
    change k < 4 at lt
    rw [Field.bytes, ← a.magic, List.getElem?_eq_getElem (by simpa [ServiceLoader.block] using lt)]
    simp only [ServiceLoader.block, Field.base, List.getElem_ofFn, Option.getD_some]
  | count =>
    rw [Field.base, Field.bytes, Transmit.digit m (by decide) lt, a.number]

theorem length (n : Nat) : (payload n).length = 12 := by
  rw [payload, List.length_append, Sys.KResident.putLE_length]
  decide +kernel

#print axioms Field.length
#print axioms Content.byte
#print axioms length

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
