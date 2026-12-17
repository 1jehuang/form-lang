import FormLang.Architecture.ServiceResidentResponsive
import FormLang.Architecture.ServiceResidentReview

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
/-- Absolute input cursor, *not* the number of status polls. The frozen
input at entry to a scrub records the last actual receive. -/
def rx : Result → Nat
  | .next p => p.io.rx
  | .quiet s => s.rx
  | .parked _ _ t => t.rx
  | .exit _ t _ => t.rx

/-- Compare only bytes present in the reviewed stream and consumed before
`limit`. No premise about a future ACK, STOP, or the unread tape suffix. -/
def Agrees (d : Status) (i limit : Nat) (input : List UInt8) : Prop :=
  ∀ k, k < input.length → i + k < limit → input[k]? = some (d (i + k))

/-- An actual, contiguous run of received bytes. -/
def Chunk (d : Status) (i : Nat) (bs : List UInt8) : Prop :=
  ServiceResident.Raw.window d i bs.length = bs

/-- Enough alignment to compare batches. No equality of total banks. -/
structure AtPort (p : Port) (u : Sys.KResident.State) : Prop where
  index : p.index = u.cursor
  count : p.count = u.count

/-- For failed replies, interrupted inputs and live prefixes, only a
prefix of the planned publications need exist. Successful OUT has neither
unissued entries nor unread bytes. -/
structure Matches (beginAt : Nat) (input : List UInt8) (planned actual : List Entry)
    (dst : Result) : Prop where
  part : ∃ tail, planned.map Entry.frame = actual.map Entry.frame ++ tail
  full : ∀ {t z}, dst = .exit true t z →
    planned.map Entry.frame = actual.map Entry.frame ∧ rx dst = beginAt + input.length

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
