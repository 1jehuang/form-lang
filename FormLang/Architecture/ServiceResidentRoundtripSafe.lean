import FormLang.Architecture.ServiceResidentRoundtripTurn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
/-- The frozen pre-wipe memory is only an input. Check the RAM after the
recorded stores, the actual OUT, all registers and the final flags. -/
def Erased (ok : Bool) (base : S) (z : Scrub.S) :=
  z.out = some (0xf4,Scrub.codeFor ok) ∧
    Cleared (Scrub.ram (bytes (machine base)) z.stores) ∧
    z.zf = true ∧ z.df = false ∧ z.ie = false ∧
      ∀ q, q < 16 → z.r q = if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0

/-- Terminal cases are disjoint from a successful return to the NEXT port. -/
def Safe (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (u w : Status) (irq : Mask.Supply) : Result → Prop
  | .next p => Ready ram origin h p
  | .quiet s => Mask.Forever u w irq s
  | .parked s n t => Mask.Stuck u w irq s n t
  | .exit ok t z => Erased ok t z

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}

theorem erased {x : XSt} (a : Done.End x u w irq s n t ok) : Erased ok t (Done.last t ok) :=
  ⟨a.out,a.zero,a.flags.1,a.flags.2.1,a.flags.2.2,a.registers⟩

#print axioms Erased
#print axioms Safe
#print axioms erased

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
