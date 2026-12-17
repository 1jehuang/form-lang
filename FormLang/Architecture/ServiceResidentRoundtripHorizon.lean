import FormLang.Architecture.ServiceResidentRoundtripTotal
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

/-- Every fixed set of drivers admits each finite observation horizon.
The only short traces are at classified exits or at idle readers. -/
theorem horizon (r : Ready ram origin h p) (f : Controller.Inputs) (u w : Status)
    (irq : Mask.Supply) (n : Nat) :
    ∃ xs dst, Session ram origin h f u w irq p xs dst ∧ xs.length ≤ n ∧
      (Final dst ∨ xs.length = n) := by
  induction n generalizing p with
  | zero => exact ⟨_,_,.nil r,Nat.le_refl _,.inr rfl⟩
  | succ n ih =>
    obtain ⟨_,_,_,d,t⟩ := total r f u w irq
    by_cases stop : Final d
    · exact ⟨_,_,.last r t stop,Nat.succ_le_succ (Nat.zero_le _),.inl stop⟩
    obtain ⟨q,rfl⟩ : ∃ q, d = .next q := by
      cases d with
      | next q => exact ⟨q,rfl⟩
      | _ => exact False.elim (stop trivial)
    obtain ⟨xs,d,path,bound,done⟩ := ih (t.advance rfl).1
    refine ⟨_,_,.more r t path,Nat.succ_le_succ bound,done.imp_right ?_⟩
    exact fun eq => congrArg Nat.succ eq

/-- A 64-bit serial admits only finitely many nonempty batches. This is
a *classification*, not a liveness assumption: infinite clean waiting
and a parked CPU are explicit alternatives to a scrubbed OUT. -/
theorem closed (r : Ready ram origin h p) (f : Controller.Inputs) (u w : Status)
    (irq : Mask.Supply) :
    ∃ xs dst, Session ram origin h f u w irq p xs dst ∧ Final dst ∧ Safe ram origin h u w irq dst ∧
      xs.length ≤ 2^64 - p.count := by
  obtain ⟨xs,d,path,bound,done⟩ := horizon r f u w irq (2^64 - p.count)
  refine ⟨xs,d,path,?_,path.safe,bound⟩
  rcases done with stop | eq
  · exact stop
  cases d with
  | next q =>
    obtain ⟨fit,_,finish⟩ := path.limit
    have len := (finish q rfl).1
    omega
  | _ => trivial

#print axioms horizon
#print axioms closed

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
