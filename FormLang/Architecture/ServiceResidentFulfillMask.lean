import FormLang.Architecture.ServiceResidentFulfillPayload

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
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- One observed admissible mask and a schedule starting *after* its two RX bytes.
The interrupt premise covers just the clean misses before the first byte. -/
def Input (st d : Status) (irq : Mask.Supply) (s : S) (mask : Nat) (ops : List Op) (j : Nat) : Prop :=
  ∃ lo hi, Mask.pair d s = mask ∧ Mask.Seen st d s lo hi ∧
    Mask.Enough irq s.reads (lo-s.reads-1) ∧ Supply st d irq hi (s.rx+2) ops j

def following (h : Header) (u : Sys.KResident.State) (b : Batch) (bs : List Batch) :=
  receive (Submit.packets b.packets) ++ (exchange h.nonce (play u b).entries ++
    (advance (play u b).after.count ++ rounds h (play u b).after bs))

private theorem decode (m : Nat) (fit : m < 2^16) :
    Mask.word (UInt8.ofNat m) (UInt8.ofNat (m/256)) = m := by
  simp only [Mask.word, UInt8.toNat_ofNat']
  omega

theorem request (ok : b.Valid h u) (enabled : s.r15 = h.enabled)
    (a : Supply st d irq s.reads s.rx (rounds h u (b :: bs)) j) :
    Input st d irq s b.mask (following h u b bs) j := by
  simp only [rounds, Traffic.turn, List.append_assoc] at a
  change Supply st d irq s.reads s.rx (.idle (UInt8.ofNat b.mask) ::
    .rx (UInt8.ofNat (b.mask / 256)) :: following h u b bs) j at a
  obtain ⟨lo,hi,eq,low,high,wake,rest⟩ := sample a
  have pair := eq.trans (decode b.mask ok.maskFits)
  exact ⟨lo,hi,pair,⟨low,high,by rw [pair,enabled,ok.subset]⟩,wake,rest⟩

theorem stop (a : Supply st d irq s.reads s.rx (rounds h u []) j) :
    Input st d irq s 0 (send (Sys.KResident.done u.count)) j := by
  rw [rounds] at a
  obtain ⟨lo,hi,eq,low,high,wake,rest⟩ := sample a
  have pair : Mask.pair d s = 0 := eq
  exact ⟨lo,hi,pair,⟨low,high,by simp [pair]⟩,wake,rest⟩

#print axioms Input
#print axioms following
#print axioms request
#print axioms stop

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
