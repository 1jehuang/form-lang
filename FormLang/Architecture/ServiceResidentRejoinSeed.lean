import FormLang.Architecture.ServiceResidentRejoinAgenda

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open Sys.KReady.Progress (Call Drain maskFlag)
open Sys.KResident (History)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank} {tail : List Entry}
  {row : Circulate.Row} {rows : List Circulate.Row} {dst : Circulate.End}

theorem Agenda.first {s v j b y}
    (run : Circulate.BatchRun ram origin hdr f k n bank s st d b j y v rows dst) :
    Agenda n (Sys.KResident.bank (Repeat.snapshot k n bank).accounts)
      (Sys.KResident.play (Repeat.snapshot k n bank) b).entries k ((Enroll.machine y).r 13) := by
  have cursor := run.loaded.start.cursor
  obtain ⟨cs, last, drain, _⟩ := Sys.KReady.Progress.seed_drain cursor (maskFlag b.mask)
  have order := (Sys.KReady.Progress.drain_play (s := Repeat.snapshot k n bank)
    (b := b) cursor drain).2.2.1
  rw [run.loaded.active.mask]
  exact ⟨⟨_, _, Sys.KResident.play_history (Repeat.snapshot k n bank) b⟩, cursor,
    cs, last, drain, order⟩

#print axioms Agenda.first

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
