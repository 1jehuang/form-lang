import FormLang.Architecture.ServiceResidentEnrollTimeline
import FormLang.Architecture.ServiceResidentEnrollSplit
import FormLang.Architecture.ServiceResidentEnrollPricing
import FormLang.Architecture.ServiceResidentEnrollRecover

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentWipe ServiceResident.Raw
open ServicePilotLiveDecode (bytes)

/-- Earlier failures are still terminal in the extended machine. These
views use the saved registers and RAM at the actual wipe site. -/
def State.sent : State → Bytes
  | .prior (.prior (.setup _)) => []
  | .prior (.prior (.serial _ v)) | .prior (.prior (.scrub _ v _)) => v.sent
  | .prior (.intake _ v) | .prior (.refusal _ v _) => v.sent
  | .header v | .refusal v _ => v.sent

def State.cleaned (x : XSt) : State → Option (XSt × Scrub.S)
  | .prior (.prior (.scrub p u s)) => some (Hello.returned x p u,s)
  | .prior (.refusal p r s) => some (Nonce.returned x p r,s)
  | .refusal v s => some (machine v,s)
  | _ => none

structure Failure (x : XSt) (st d : Status) (j : Nat) (xs : List Traffic.Op)
    (tag : Tag) (n : Nat) (t : State) : Prop where
  refused : tag = .rejected
  limit : n ≤ 2288023933
  polls : reads t = j
  consumed : cursor t = (Traffic.stream false xs).length
  emitted : t.sent = Traffic.stream true xs
  clock : ∀ ie, Timeline x ie st d n t
  wipe : ∃ w, t.cleaned x = some (w,Scrub.final resident w.r false) ∧
    ServiceResident.Callee x w ∧ ServiceResidentBus.Certified w 0x1003da false 20523

def price (j : Nat) (h : Header) := 1720 + 8*j + 106*h.accounts.length

def opening (h : Header) := Traffic.send Hello.bytes ++ Traffic.receive (putLE 8 h.nonce) ++ payload h

/-- This cut is after the READY echo, before the first batch read. The
receipt may still go on to reject a later batch or wait at an idle poll. -/
structure Started (ram : BootByteWalk.Bytes) (x : XSt) (st d : Status)
    (h : Header) (v : S) : Prop where
  valid : h.Valid
  installed : Installed ram x h v
  tape : window d 0 h.bytes.length = h.bytes
  rx : v.rx = h.bytes.length
  tx : v.sent = Hello.bytes ++ (marker ++ putLE 8 h.nonce)
  minimum : 1960 + 234*h.accounts.length ≤ price v.reads h
  maximum : price v.reads h ≤ 2288003416
  clock : ∀ ie, Timeline x ie st d (price v.reads h) (.header v)

def Linked (ram : BootByteWalk.Bytes) (x : XSt) (st d : Status) (j : Nat)
    (xs : List Traffic.Op) (tag : Tag) :=
  (∃ n t, Failure x st d j xs tag n t) ∨
  ∃ h v rest, Started ram x st d h v ∧ v.reads ≤ j ∧ xs = opening h ++ rest ∧
    Traffic.Walk st 0 (opening h) v.reads true (opening h)

#print axioms Linked

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
