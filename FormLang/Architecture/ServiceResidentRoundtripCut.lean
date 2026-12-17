import FormLang.Architecture.ServiceResidentRoundtripIntakeCut
import FormLang.Architecture.ServiceResidentRoundtripIndex
import FormLang.Architecture.ServiceResidentRoundtripSchedule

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

/-- A charge offset in a turn has an actual prefix certificate, including
its endpoint. Handovers consume no extra instruction. -/
theorem Turn.cut (r : Turn ram origin h f u w irq p rows k m dst) (ie : Bool) (le : i ≤ k+m) :
    Cut ram origin h f ie u w irq p rows i := by
  cases r with
  | broken path => exact writing path le
  | quiet sent _ => exact writing sent le
  | @parked k s n t sent miss =>
    by_cases early : i < k
    · exact writing sent (Nat.le_of_lt early)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    have within := Nat.le_of_add_le_add_left le
    obtain ⟨_,path,rx,live⟩ := miss.cuts j within
    exact .asleep sent miss within path rx live
  | stop sent read _ => exact reading sent read (by omega)
  | declined input path => exact admitted input path (by omega)
  | @served k m s b j y v rows out dst input run _ =>
    by_cases late : k+m+Submit.price b s.reads j ≤ i
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le late
      exact .service input run (by omega)
    exact admitted input (.probe run.loaded) (Nat.le_of_lt (Nat.lt_of_not_ge late))

/-- Locate a strict prefix of any finite projection, even in the last
unsuccessful turn, and recover the preceding live session. See 'separate'
for disjointness. At the right endpoint use 'Session.safe'. -/
theorem Session.cut (r : Session ram origin h f u w irq p xs dst) (ie : Bool) (lt : k < (xs.map Leg.cost).sum) :
    ∃ (i : Nat) (a : Leg) (j : Nat), xs[i]? = some a ∧
      k = ((xs.take i).map Leg.cost).sum + j ∧ j < a.cost ∧
      Session ram origin h f u w irq p (xs.take i) (.next a.start) ∧
      Turn ram origin h f u w irq a.start a.rows a.work a.mask a.result ∧
      Cut ram origin h f ie u w irq a.start a.rows j := by
  obtain ⟨i,a,j,ix,eq,within⟩ := locate lt
  obtain ⟨past,turn,_⟩ := r.atIndex ix
  exact ⟨i,a,j,ix,eq,within,past,turn,turn.cut ie (Nat.le_of_lt within)⟩

#print axioms Turn.cut
#print axioms Session.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
