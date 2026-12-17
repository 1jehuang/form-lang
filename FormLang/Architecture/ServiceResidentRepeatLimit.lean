import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

theorem serial {origin x : XSt} {i n : Nat} (p : Refusal.Armed origin x)
    (seq : x.m.mem 0x11b400 = n) (fit : n < 2^64) :
    ∃ y : XSt, Packet.Trail i 2 (Packet.entry x) ⟨if n = 2^64-1 then 0x11e77c else 0x11e5bb,y⟩ ∧
      y.r = x.r ∧ y.m.mem = x.m.mem ∧ Refusal.Armed origin y := by
  subst n
  obtain ⟨y, trail, regs⟩ := Packet.serial (x := x) p.code.text i fit
  have mem : y.m.mem = x.m.mem := trail.frame.mem
  exact ⟨y, trail, regs, mem, p.rebase mem (congrFun regs RSP) (congrFun regs 14)⟩

#print axioms serial

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
