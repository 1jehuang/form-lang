import FormLang.Architecture.ServiceResidentAdvancePlan
import FormLang.Architecture.ServiceResidentAbortCausal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- Keep the already consumed prefix and use an arbitrary local suffix.
The proof only needs a history up to the end of this ACK, not an approved
trace for future operations or a boot on the modified inputs. -/
def graft (n : Nat) (past future : Status) : Status := fun q =>
  if q < n then past q else future q

def amend (a : Transmit.Slot) (j k : Nat) := {a with afterTX := j, afterACK := k}

theorem fresh {n q : Nat} {past future : Status} (h : n ≤ q) :
    graft n past future q = future q := ite_eq_right (Nat.not_lt.mpr h)

#print axioms fresh

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
