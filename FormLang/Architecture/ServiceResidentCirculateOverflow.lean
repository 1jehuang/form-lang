import FormLang.Architecture.ServiceResidentCirculateBoundary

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

theorem Boundary.full (p : Boundary ram origin h n s (e::es) x) (top : n = 2^64-1)
    (number : e.number = n+1) (u w : Status) (io : Channels) :
    ∃ bad b, Repeat.Overflow ram origin h.nonce s e es x bad ∧
      Refusal.Recovery origin bad u w io.reads io.rx io.sent b := by
  subst n
  obtain ⟨bad,guard,regs,memory,armed⟩ :=
    Repeat.serial (i := e.frame.owner) p.armed p.live.seq p.fit
  rw [ite_eq_left rfl] at guard
  obtain ⟨b,recovery⟩ := armed.recover u w io.reads io.rx io.sent
  exact ⟨bad,b,⟨number,p.live,p.clean,p.words,guard,regs,memory,armed⟩,recovery⟩

theorem teardown {ram origin nonce s e es x bad b u w} {io : Channels}
    (ov : Repeat.Overflow ram origin nonce s e es x bad)
    (recov : Refusal.Recovery origin bad u w io.reads io.rx io.sent b)
    (ie : Bool) (irq : Mask.Supply) :
    Resume.drive origin ie u w irq 20536 (Resume.latch (.issue io (Packet.entry x))) =
      some (.prior (.failed (.post (.scrub b (Done.last b false))))) ∧
    Resume.Erased (.post (.scrub b (Done.last b false))) := by
  obtain ⟨run,out,_,zero,zf,df,off,regs⟩ := Repeat.fail_closed recov ie u w irq
  have front := Repeat.packet ov.guard origin ie u w irq io
  exact ⟨Resume.prior (Repeat.link front (Repeat.failed run)),
    ⟨b,Done.last b false,rfl,out,zero,zf,df,off,regs⟩⟩

#print axioms Boundary.full
#print axioms teardown

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
