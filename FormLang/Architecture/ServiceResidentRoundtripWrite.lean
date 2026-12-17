import FormLang.Architecture.ServiceResidentRoundtripPort
import FormLang.Architecture.ServiceResidentRoundtripKeep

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}

theorem Ready.sent (r : Ready ram origin h p)
    (ok : Notify.Outcome origin p.cpu p.count u p.io.reads p.io.rx p.io.sent j true ops s) :
    Waiting ram origin h p s ∧ counter (machine s) = counter p.cpu := by
  have d := r.boundary
  have same : Mask.Keeps (Notify.entry p.cpu p.io.reads p.io.rx p.io.sent).base s.base := by
    rw [ok.base]; exact Mask.Keeps.self p.cpu
  have credit : Credit p.cpu p.count :=
    ⟨d.words, d.object, d.literal, d.marker, d.inactive, d.metered, d.fit⟩
  have result := kept (s := Notify.entry p.cpu p.io.reads p.io.rx p.io.sent) (t := s)
    (n := p.count) (by rw [Notify.entry_cpu]; exact credit) same
  rw [Notify.entry_cpu] at result
  obtain ⟨live, table, clean⟩ := Renew.remains (s := Notify.entry p.cpu p.io.reads p.io.rx p.io.sent)
    (v := s) (ram := ram) (nonce := h.nonce) (count := p.count) (bank := p.bank) (fs := [])
    (idx := Sys.Kernel.rec p.index) (mask := 0)
    (by rw [Notify.entry_cpu]; exact d.live) (by rw [Notify.entry_cpu]; exact r.table)
    (by rw [Notify.entry_cpu]; exact d.clean) same ok.sp
  refine ⟨⟨⟨ok.success rfl, ?_, ?_⟩, live, table, clean, result.1,
    (Permit.next ok).trans d.enabled, r.index⟩, result.2⟩
  · rw [ok.base]; exact d.armed
  · rw [ok.base]; exact ⟨d.literal, d.live.seq⟩

#print axioms Ready.sent
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
