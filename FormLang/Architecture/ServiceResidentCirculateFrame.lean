import FormLang.Architecture.ServiceResidentCirculateBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

private theorem transport (p : Boundary ram origin h n s es x) (fr : Scheduler.Frame x y)
    (zero : y.r 14 = 0) (enabled : y.r 15 = x.r 15) (ports : Transmit.Ports y) :
    Boundary ram origin h n s es y := by
  have low (a : Nat) (ha : a < 0x101000) : y.m.mem a = x.m.mem a :=
    fr.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)
  exact ⟨p.live.transport fr, Advance.moved p.armed fr zero, p.clean.transport fr,
    p.words.frame fr, enabled.trans p.enabled, ports, p.object.keep low, p.literal.keep low,
    p.marker.keep (low _ (by decide)),
    (fr.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)).trans p.inactive,
    fr.count ▸ p.metered, p.fit⟩

theorem Boundary.picked (p : Boundary ram origin h n s es x) (r : Scheduler.Pick x y m c) :
    Boundary ram origin h n s es y :=
  transport p r.frame ((Refusal.picked r (r.frame.sp.trans p.armed.sp)).trans p.armed.zero)
    (Permit.picked r) (Transmit.picked p.ports r)

theorem Boundary.vacant (p : Boundary ram origin h n s es x) (r : Advance.Vacant x y ptr m c) :
    Boundary ram origin h n s es y := by
  refine transport p r.frame r.regs.2.2.2 ?_ r.ports
  obtain ⟨z, miss, rfl⟩ := r.miss
  have eq := Permit.returned miss.call
  exact eq

#print axioms Boundary.picked
#print axioms Boundary.vacant

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
