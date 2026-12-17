import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripWipe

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

/-- Count even a publication whose ACK never succeeds. The exhausted
comparison, in contrast, issues no additional serial number. -/
theorem Turn.fit (r : Turn ram origin h f u w irq p rows k m dst) (ready : Ready ram origin h p) :
    p.count + rows.length < 2^64 := by
  cases r with
  | served _ run _ => exact run.path.volume.1
  | _ => exact ready.boundary.fit

theorem Session.safe (r : Session ram origin h f u w irq p xs dst) : Safe ram origin h u w irq dst := by
  induction r with
  | nil ready => exact ready
  | last _ t _ => exact t.safe
  | more _ _ _ ih => exact ih

/-- No reset can extend the serial horizon. Every successful turn
publishes at least one record, with at most one final attempt that need
not publish. -/
theorem Session.limit (r : Session ram origin h f u w irq p xs dst) :
    p.count + (records xs).length < 2^64 ∧ xs.length ≤ (records xs).length + 1 ∧
    (∀ q, dst = .next q → xs.length ≤ (records xs).length ∧
      q.count = p.count + (records xs).length) := by
  induction r with
  | nil ready =>
    refine ⟨ready.boundary.fit, Nat.zero_le _, ?_⟩
    rintro q eq
    cases eq
    exact ⟨Nat.zero_le _,rfl⟩
  | last ready turn stop =>
    simp only [records,List.flatMap_cons,List.flatMap_nil,List.append_nil,Leg.entries,
      List.length_map,List.length_cons,List.length_nil]
    exact ⟨turn.fit ready, Nat.succ_le_succ (Nat.zero_le _), fun q eq => False.elim (show Final (.next q) from eq ▸ stop)⟩
  | more _ turn _ ih =>
    obtain ⟨_,pos,cnt⟩ := turn.advance rfl
    obtain ⟨fit,len,endAt⟩ := ih
    simp only [records,List.flatMap_cons,List.length_append,Leg.entries,List.length_map,
      List.length_cons] at *
    refine ⟨by omega,by omega,fun q eq => ?_⟩
    obtain ⟨bound,serial⟩ := endAt q eq
    constructor <;> omega

#print axioms Turn.fit
#print axioms Session.safe
#print axioms Session.limit

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
