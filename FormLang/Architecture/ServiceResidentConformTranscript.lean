import FormLang.Architecture.ServiceResidentConformAlign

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

theorem Moved.join_sent {ram x h f st d irq p rows k m r}
    (leg : Turn ram x h f st d irq p rows k m (.next r)) {u b next sent later actual dst}
    (step : Moved h p r rows u b d (rx dst) next)
    (tail : Aligned h r next sent later actual dst) {t z} (yes : dst = .exit true t z)
    (eq : (play u b).entries ++ later = rows.map Row.entry ++ actual) :
    t.sent = p.io.sent ++ Notify.payload p.count ++ ((play u b).bytes h.nonce ++ sent) := by
  have len := congrArg List.length step.frames
  rw [List.length_map, List.length_map] at len
  have entries := List.append_inj_left eq len
  rw [tail.sent yes (List.append_inj_right eq len), (leg.transcript rfl).1,
    step.port.count, Sys.KResident.Turn.bytes, entries, List.flatMap_map]
  simp only [Notify.payload, List.append_assoc]

#print axioms Moved.join_sent

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
