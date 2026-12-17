import FormLang.Architecture.ServiceResidentRoundtripPort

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

variable {ram f nonce st d j ops x e a pub bank fs t n z}
variable {origin : XSt} {c : Call} {y : XSt}

theorem source_image (p : Echo.Receipt ram f nonce st d j ops x e a pub bank fs t n z)
    (q : Advance.Passage origin x e c [] z y) (obj : Reclaim.Object x.m.mem) :
    Reclaim.Object y.m.mem ∧ Issue.Words y := by
  constructor
  · obtain ⟨_, _, _, _, _, b, _, _, settled, _, _, _, out, _⟩ := p.sent.origin.path
    apply Reclaim.Object.scheduled _ q.frame
    apply (obj.keep (Renew.published_low settled)).keep
    intro addr lo
    have ack := (p.safe p.ack.path.run).2.2.2.1 addr (by unfold Echo.Scratch; omega)
    have tx : (Transmit.machine t).m.mem = pub.m.mem := p.sent.path.frame.2.2.1
    rw [ack, tx, out.memory]
  · obtain ⟨_, _, _, _, live, _⟩ := q.drained p
    intro i hi
    rw [live.held i hi, ← p.final.2.1 i hi]
    exact (Advance.account p q.source.words).1 i hi

#print axioms source_image
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
