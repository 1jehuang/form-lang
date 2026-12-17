import FormLang.Architecture.ServiceResidentEchoWaitNonce
import FormLang.Architecture.ServiceResidentEchoWaitSub
import FormLang.Architecture.ServiceResidentEchoDeposit
import FormLang.Architecture.ServiceResidentEchoCursor
import FormLang.Architecture.ServiceResidentEchoCharge

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)

theorem wait (w : Reader) {c st d i r j x ok n} (a : Cursor w c n)
    (p : Traffic.Poll st i (.rx x) j ok) :
    At st d (w.poll st i j ok) c w.beginPC i r c (if ok then w.readPC else w.failPC) j r := by
  cases w with
  | nonce => exact wait_nonce a.text p
  | sub => exact wait_sub a.text (a.sub rfl).1 p

/-- The status cursor advances on every poll. The data cursor and the
scratch destination advance together, only after a successful poll. -/
theorem Charge.read {w st i xs j ok bs n d c r} (h : Charge w st i xs j ok bs n)
    (a : Cursor w c xs.length) (f : Follows d r (Traffic.receive xs)) :
    At st d n c (w.head xs.length) i r (w.move c bs)
      (if ok then w.donePC else w.failPC) j (r+bs.length) := by
  induction h generalizing c r with
  | done i => rw [Reader.move_nil]; exact At.idle st d c w.donePC i r
  | stop p => rw [Reader.move_nil]; exact wait w a p
  | @move i mid j x xs ok bs n p _ ih =>
    change Follows d r (.rx x :: Traffic.receive xs) at f
    obtain ⟨eq,rest⟩ := Enroll.first_byte f
    have dep := deposit (st:=st) (d:=d) (i:=mid) (r:=r) w a
    rw [eq] at dep
    have run := ((wait (d:=d) (r:=r) w a p).join dep).join (ih (a.next x) rest)
    rw [Reader.move_cons, List.length_cons (a:=x) (as:=bs)]
    rw [show r+(bs.length+1) = r+1+bs.length by omega]
    exact run

#print axioms wait
#print axioms Charge.read

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
