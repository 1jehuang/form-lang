import FormLang.Architecture.ServiceResidentConformParse
import FormLang.Architecture.ServiceResidentConformFrames
import FormLang.Architecture.ServiceResidentConformStep
import FormLang.Architecture.ServiceResidentConformCount
import FormLang.Architecture.ServiceResidentConformStop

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
/-- The reference dialogue counts NEXT at the *end* of a played batch.
The projected turn starts just *before* the preceding NEXT. Keep that
marker in the conclusion, not in a hypothesis on transmitted bytes. -/
structure Aligned (h : Header) (p : Port) (input output : List UInt8)
    (planned actual : List Entry) (dst : Result) : Prop
    extends Matches p.io.rx input planned actual dst where
  sent : ∀ {t z}, dst = .exit true t z → planned = actual →
    t.sent = p.io.sent ++ Notify.payload p.count ++ output

/-- The next port agrees with the reviewed tail at an absolute RX index.
The data tape, not a predictor response, supplies all consumed bytes. -/
structure Moved (h : Header) (p r : Port) (rows : List Row) (u : Sys.KResident.State)
    (b : Batch) (d : Status) (limit : Nat) (next : List UInt8) : Prop where
  frames : (play u b).entries.map Entry.frame = (rows.map Row.entry).map Entry.frame
  port : AtPort r (play u b).after
  cursor : r.io.rx = p.io.rx + b.bytes.length + ((play u b).acks h.nonce).length
  rest : Agrees d r.io.rx limit next

#print axioms Aligned
#print axioms Moved

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
