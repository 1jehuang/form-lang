import FormLang.Architecture.ServiceResidentCirculateCredit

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

/-- Transfer credit across the actual packet writes, not an installed
copy of the table. The scheduled ledger agrees on exactly the live slots. -/
theorem Credit.loaded (cr : Credit (machine s) count) (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    Boundary ram origin h count (Sys.KResident.bank (Repeat.snapshot i count bank).accounts)
      (play (Repeat.snapshot i count bank) b).entries (machine y) := by
  obtain ⟨_,_,_,_,enabled,saved,clean,code,text⟩ := read.start.keep read.scan.front
  have ports : Transmit.Ports (machine s) := ⟨read.start.status,read.start.port⟩
  have low (p) (hp : p < 0x101000) : (machine y).m.mem p = (machine s).m.mem p :=
    read.scan.front.keep p (by unfold Submit.Away; omega)
  have anchor : Refusal.Armed origin (machine y) :=
    ⟨⟨saved,text,Repeat.zero read⟩,code,read.rows.sp,Controller.source_ready read.rows.ready.source⟩
  refine ⟨(Repeat.reorder read).1,anchor,clean,cr.words.keep ?_,enabled,
    Transmit.submitted ports read.scan.front,cr.object.keep low,cr.literal.keep low,
    cr.marker.keep (low _ (by decide)),?_,read.timer ▸ cr.metered,cr.fit⟩
  · intro p lo hi
    exact read.scan.front.keep p (by unfold Submit.Away; omega)
  · exact (read.scan.front.keep 0x109000 (by unfold Submit.Away; omega)).trans cr.inactive

#print axioms Credit.loaded

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
