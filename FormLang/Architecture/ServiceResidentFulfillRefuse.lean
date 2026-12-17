import FormLang.Architecture.ServiceResidentFulfillSupply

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

variable {ram : BootByteWalk.Bytes} {x : XSt} {st d : Status}
variable {h : Header} {b : Batch} {s y t : S} {i j k n : Nat}

/-- Ready rows exclude rejection in the fixed 64-bit resident projection. -/
theorem no_reject {bal : Bank} (start : Refill.Start ram x h i n bal s)
    (a : Submit.ReadyRows h s.bp st d s.reads s.rx j b)
    (bad : Submit.Rejected ram x h st d s k y t) : False := by
  obtain ⟨_, v, loaded⟩ := start.load a
  have path := loaded.scan.path
  have eq := (path.first k).mp ⟨y, bad.path.path.run, bad.path.endAt⟩
  subst k
  have stop : y = v := Option.some.inj (bad.path.path.run.symm.trans path.path.run)
  have pc := bad.pc.symm.trans ((congrArg S.pc stop).trans loaded.scan.entry.2.1)
  exact (by decide : (0x11e450 : Nat) ≠ 0x11ec40) pc

#print axioms no_reject

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
