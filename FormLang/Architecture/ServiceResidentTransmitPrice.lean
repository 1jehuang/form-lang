import FormLang.Architecture.ServiceResidentTransmitSplit
import FormLang.Architecture.ServiceResidentTransmitWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Polling cost counted at the LSR reads. The last failed attempt either
jumps immediately on line error or executes the final decrement and branch. -/
def pulse (st : Status) (i j : Nat) (ok : Bool) : Nat :=
  if ok then 8*(j-i) else if st (j-1) &&& 0x1e = 0 then 8*(j-i)+2 else 8*(j-i)-1

/-- A failed field incurs its pointer setup but no OUT for the refused byte. -/
def over : List Field → Nat → Nat
  | [], _ => 0
  | w::ws, n => w.setup + (if n < w.size then w.extra*n
      else w.extra*w.size + over ws (n-w.size))

def bill (st : Status) (i j : Nat) (ok : Bool) (n : Nat) := pulse st i j ok + over fields n

theorem pulse_join {st : Status} {i k j : Nat} {ok : Bool} (l : i ≤ k) (r : k ≤ j)
    (fail : ok = false → k < j) : pulse st i j ok = 8*(k-i) + pulse st k j ok := by
  cases ok with
  | true => simp only [pulse, ↓reduceIte]; omega
  | false =>
    have := fail rfl
    simp only [pulse, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

#print axioms bill
#print axioms pulse_join

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
