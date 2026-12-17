import FormLang.Architecture.ServiceResidentCirculateTotal
import FormLang.Architecture.ServiceResidentCirculateLoaded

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
/-- From the loaded CALL to one of the three stops. The time at CALL
belongs to the outer intake, not to the first selector. -/
structure BatchRun (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (f : Controller.Inputs) (i count : Nat) (bank : Bank) (s : S) (u w : Status)
    (b : Batch) (j : Nat) (y v : S) (rows : List Row) (out : End) : Prop where
  loaded : Refill.Loaded ram origin h i count bank s u w b j y v
  called : Repeat.enter v = .scan (Repeat.channels v) (start true (machine y))
  path : Chain ram origin h f u w count (Sys.KResident.bank (Repeat.snapshot i count bank).accounts)
    (play (Repeat.snapshot i count bank) b).entries true (machine y) (Repeat.channels v) rows out

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

theorem batch (cr : Credit (machine s) count) (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (f : Controller.Inputs) : ∃ rows out, BatchRun ram origin h f i count bank s u w b j y v rows out := by
  obtain ⟨cs,last,drain,_⟩ := Sys.KReady.Progress.seed_drain read.start.cursor (maskFlag b.mask)
  have order := (drain_play (s := Repeat.snapshot i count bank) (b := b) read.start.cursor drain).2.2.1
  have nonempty : (play (Repeat.snapshot i count bank) b).entries = [] → true = false := by
    intro hnil
    obtain ⟨c,rest,eq,_⟩ := Repeat.head (r := ⟨cs,last⟩) read drain
    change cs = c::rest at eq
    rw [hnil,eq] at order
    contradiction
  obtain ⟨rows,out,path⟩ := total (play_history (Repeat.snapshot i count bank) b) (cr.loaded read)
    read.active drain.1 drain.2 order nonempty f u w (Repeat.channels v)
  refine ⟨rows,out,read,?_,path⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,cache,_⟩ := read.pick
  rw [Repeat.enter, Repeat.cache read.scan,cache]
  rfl

#print axioms batch

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
