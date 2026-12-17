import FormLang.Architecture.ServiceResidentFulfillTransfer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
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
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {st d : Status} {irq : Mask.Supply} {s : S} {ops : List Op} {j : Nat}

theorem sample {c e : UInt8} (a : Supply st d irq s.reads s.rx (.idle c :: .rx e :: ops) j) :
    ∃ lo hi, Mask.pair d s = Mask.word c e ∧
      Poll st s.reads (.idle (d s.rx)) lo true ∧ Poll st lo (.rx (d (s.rx+1))) hi true ∧
      Mask.Enough irq s.reads (lo-s.reads-1) ∧ Supply st d irq hi (s.rx+2) ops j := by
  obtain ⟨hi, pre, rest⟩ := Supply.split (front := [.idle c, .rx e]) (rest := ops) a
  have bytes : [c, e] = [d s.rx, d (s.rx+1)] := pre.data
  simp only [List.cons.injEq, and_true] at bytes
  obtain ⟨rfl, rfl⟩ := bytes
  cases pre.poll with
  | move low tail =>
    cases tail with
    | move high last =>
      cases last
      exact ⟨_, _, rfl, low, high, pre.wake (pre := []) (post := [.rx (d (s.rx+1))]) rfl (.done _) low, rest⟩

#print axioms sample

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
