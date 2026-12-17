import FormLang.Architecture.ServiceResidentNotify

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
/-- The DONE literal straddles two aligned words. It is distinct from
both the controller text window and the adjacent NEXT bytes. -/
def Literal (m : Prime.Mem) : Prop :=
  ServiceLoader.block (Prime.image m) 0x1007ce 4 = "DONE".toUTF8.toList

def Present (x : XSt) (_ : Entry) := Literal x.m.mem

/-- Reuse the *returned* register state and current sequence, not a fresh
enrollment with zero replies. All evidence here is derived at the drain. -/
structure Ready (origin : XSt) (count : Nat) (s : S) : Prop where
  start : Mask.Start origin s
  armed : Refusal.Armed origin s.base
  content : Done.Content s.base.m.mem count

/-- The mask and DONE paths share a single instruction clock. Extend the
existing end certificate with the bytes actually sent for this count. -/
structure Reply (x : XSt) (count : Nat) (st d : Status) (f : Mask.Supply) (s : S)
    (n j : Nat) (ok : Bool) (ops : List Traffic.Op) (t : S) : Prop extends Done.End x st d f s n t ok where
  zeroMask : Mask.pair d s = 0
  cursor : t.reads = j
  rx : t.rx = s.rx+2
  sent : t.sent = s.sent ++ ops.map Traffic.Op.byte
  complete : ok = true → ops = Traffic.send (Sys.KResident.done count)
  short : ok = false → ops.length < 12

#print axioms Literal
#print axioms Ready
#print axioms Reply

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
