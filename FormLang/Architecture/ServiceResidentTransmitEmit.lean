import FormLang.Architecture.ServiceResidentTransmitScalar
import FormLang.Architecture.ServiceResidentTransmitLedger
import FormLang.Architecture.ServiceResidentTransmitReceipt

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- All OUTs use the live value of DX. The four word sends also preserve
the read-side cache effect at the certified operand address. -/
theorem emit {w : Field} {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor w v c k) (lt : k < w.size) :
    At st w.extra c w.emit i (wrote w c (symbol w v k)) (w.afterByte k) i := by
  cases w with
  | nonce => exact emit_nonce r lt
  | number => exact emit_number r lt
  | owner => exact emit_owner r lt
  | tag => exact emit_tag r lt
  | value => exact emit_value r lt
  | epoch => exact emit_epoch r lt
  | fuel => exact emit_fuel r lt

#print axioms emit

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
