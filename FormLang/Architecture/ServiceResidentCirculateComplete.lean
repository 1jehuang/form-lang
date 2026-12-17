import FormLang.Architecture.ServiceResidentCirculateBatch
import FormLang.Architecture.ServiceResidentCirculateMatch
import FormLang.Architecture.ServiceResidentCirculateChannels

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}

theorem BatchRun.finished (p : BatchRun ram origin h f i count bank s u w b j y v rows out)
    {status : Nat} :
    (∃ idx z dst, out = .next idx z dst ∧ dst.reads = status) ↔
      count + b.submitted.length < 2^64 ∧
      ServiceResident.Raw.Follows w (s.rx + (Submit.packets b.packets).length)
        (Traffic.exchange h.nonce (play (Repeat.snapshot i count bank) b).entries) ∧
      Traffic.Walk u j (Traffic.exchange h.nonce (play (Repeat.snapshot i count bank) b).entries)
        status true (Traffic.exchange h.nonce (play (Repeat.snapshot i count bank) b).entries) := by
  obtain ⟨reads, rx, _⟩ := p.loaded.scan.reads
  rw [p.path.matches]
  simp only [Repeat.channels, reads, rx, (Repeat.reorder p.loaded).2.2]

theorem BatchRun.output (p : BatchRun ram origin h f i count bank s u w b j y v rows out)
    {idx z dst} (ok : out = .next idx z dst) :
    dst.sent = s.sent ++ ((play (Repeat.snapshot i count bank) b).entries.flatMap fun e => e.bytes h.nonce) ∧
    dst.rx = s.rx + (Submit.packets b.packets).length + 17*b.submitted.length := by
  obtain ⟨_, rx, sent⟩ := p.loaded.scan.reads
  obtain ⟨data, cursor, _⟩ := p.path.channels ok
  simp only [Repeat.channels, sent, rx, (Repeat.reorder p.loaded).2.2] at data cursor
  exact ⟨data, cursor⟩

#print axioms BatchRun.finished
#print axioms BatchRun.output

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
