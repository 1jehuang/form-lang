import FormLang.Architecture.ServiceResidentRepeat

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

theorem gate {ram origin h i count bank s u w b j y v f o}
    (a : Repeat.Leg ram origin h i count bank s u w b j y v f o) :
    ∃ z, Gate.Accepted z o.sel o.entry.frame.owner := by
  obtain ⟨_, _, _, _, _, _, _, code, _⟩ := a.loaded.start.keep a.loaded.scan.front
  obtain ⟨_, r, _, _, g, idx, post, text, map, trail⟩ :=
    Gate.returned (x := machine y) (Issue.guard code) a.loaded.rows.sp a.pick
  exact ⟨exec1 .ret r, text, map, g, idx.trans a.index, post, trail⟩

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}

theorem armed (p : Repeat.Handoff (h := h) r u w irq m v o) : Refusal.Armed origin o.sel := by
  obtain ⟨_, _, _, _, _, _, accepted, leg⟩ := p
  exact (Repeat.guarded leg.loaded.rows (Repeat.kept accepted leg.loaded)
    (Repeat.zero leg.loaded) leg.pick).1

#print axioms gate
#print axioms armed

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
