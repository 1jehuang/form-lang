import FormLang.Architecture.ServiceResidentEchoRead
import FormLang.Architecture.ServiceResidentEchoPlan
import FormLang.Architecture.ServiceResidentEchoCall
import FormLang.Architecture.ServiceResidentEchoReturn
import FormLang.Architecture.ServiceResidentEchoCompare

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (window window_length)

/-- One complete comparison attempt, including the helper's actual return
when present. A failed poll skips comparison and a mismatch stops here. -/
theorem field (w : Field) {st d c i r j ok bs n} (h : Ready c) (args : Args w c)
    (a : Part w st d i r j ok bs n) :
    At st d (w.cost ok n) c w.start i r (w.finish c bs ok) (w.exitPC c bs ok) j (r+bs.length) := by
  have cur : Cursor w.reader (w.beginRead c) (window d r w.size).length := by
    rw [window_length]; exact h.cursor w
  have read := a.read cur (window_src d r w.size)
  rw [window_length, Reader.head, ite_eq_right (by cases w <;> decide)] at read
  have len := Part.size a
  have segment := ((enter w h args).join read).join (back w h len.1 ok)
  cases ok with
  | false =>
    rw [Field.exitPC,ite_eq_right (by simp)]
    exact segment
  | true => exact segment.join (compare w h (len.2.mp rfl))

#print axioms field

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
