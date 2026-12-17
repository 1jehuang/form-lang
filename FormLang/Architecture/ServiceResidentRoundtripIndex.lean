import FormLang.Architecture.ServiceResidentRoundtripSession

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

/-- Split the fixed 64-bit resident projection at an occurrence, even when legs repeat. -/
theorem Session.atIndex (r : Session ram origin h f u w irq p xs dst) (ix : xs[i]? = some a) :
    Session ram origin h f u w irq p (xs.take i) (.next a.start) ∧
    Turn ram origin h f u w irq a.start a.rows a.work a.mask a.result ∧
    (∀ q, a.result = .next q → Session ram origin h f u w irq q (xs.drop (i+1)) dst) ∧
    (Final a.result → i+1 = xs.length ∧ dst = a.result) := by
  induction r generalizing i with
  | nil => simp at ix
  | last ready turn stop =>
    cases i with
    | zero =>
      cases Option.some.inj ix
      refine ⟨.nil ready, turn, ?_, fun _ => ⟨rfl, rfl⟩⟩
      intro q eq
      exact False.elim (show Final (.next q) from eq ▸ stop)
    | succ => simp at ix
  | more ready turn rest ih =>
    cases i with
    | zero =>
      cases Option.some.inj ix
      refine ⟨.nil ready, turn, ?_, fun bad => False.elim bad⟩
      intro q eq
      cases eq
      exact rest
    | succ i =>
      rw [List.getElem?_cons_succ] at ix
      obtain ⟨pre, current, post, final⟩ := ih ix
      exact ⟨.more ready turn pre, current, post, fun stop =>
        ⟨congrArg Nat.succ (final stop).1, (final stop).2⟩⟩

#print axioms Session.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
