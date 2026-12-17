import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripLimit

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

theorem Session.quiet (r : Session ram origin h f u w irq p xs dst)
    (e : dst = .quiet s) (ie : Bool) (k : Nat) :
    ∃ v, Done.runAt origin ie u w irq k (Done.hand ie s) = some (.active v) ∧
      v.rx = s.rx ∧ v.sent = s.sent ∧ Mask.Keeps s.base v.base ∧ ¬ Done.Terminal (.active v) := by
  subst dst
  have idle : Mask.Forever u w irq s := r.safe
  obtain ⟨v, run, path, live⟩ := Renew.forever (x := origin) idle ie k
  obtain ⟨y, other, rx, _⟩ := idle.every k
  have eq : v = y := Option.some.inj (path.run.symm.trans other.run)
  exact ⟨v, run, eq.symm ▸ rx, path.effect.2.2.1, path.keep, live⟩

theorem Session.parked (r : Session ram origin h f u w irq p xs dst)
    (e : dst = .parked s n t) (ie : Bool) :
    Done.runAt origin ie u w irq n (Done.hand ie s) = some (.active t) ∧
    t.rx = s.rx ∧ t.sent = s.sent ∧ Mask.Keeps s.base t.base ∧
    ¬ Mask.Offered irq (t.reads-1) ∧
    ∀ k, n < k → Done.runAt origin ie u w irq k (Done.hand ie s) = none := by
  subst dst
  have idle : Mask.Stuck u w irq s n t := r.safe
  obtain ⟨run, later, _⟩ := Renew.stuck (x := origin) idle ie
  exact ⟨run, idle.consumed, idle.path.effect.2.2.1, idle.path.keep, idle.absent, later⟩

#print axioms Session.quiet
#print axioms Session.parked

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
