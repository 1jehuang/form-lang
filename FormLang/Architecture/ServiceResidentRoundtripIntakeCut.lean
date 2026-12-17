import FormLang.Architecture.ServiceResidentRoundtripView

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
variable {ie : Bool}

theorem admitted {endAt} (a : Admit origin u w irq p k m s)
    (path : Refill.Outcome ram origin h p.index p.count p.bank s u w n endAt)
    (le : i ≤ k+m+n) : Cut ram origin h f ie u w irq p rows i := by
  by_cases late : k+m ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
    have within := Nat.le_of_add_le_add_left le
    obtain ⟨_,_,seen⟩ := path.cut ie within
    exact .packet a path within seen
  have early := Nat.le_of_lt (Nat.lt_of_not_ge late)
  cases a with
  | search sent pick nz =>
    exact reading sent (.search pick nz (pick.branch.pc.trans (ite_eq_right nz)))
      (Nat.le_trans early (Nat.add_le_add_left (Nat.le_add_right _ _) _))

#print axioms admitted

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
