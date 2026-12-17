import FormLang.Architecture.ServiceResidentResume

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

theorem active {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    {origin u w i r out k z} (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z))
    {ptr} (small : x.r 13 < 2^16) (table : Scheduler.Table x ptr (Advance.remaining x e)) :
    Scheduler.Active (Echo.machine z) ptr (Advance.remaining x e) :=
  ⟨table.transport (p.waiting ack).1, (p.endpoint ack small).1⟩

theorem tail {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    {origin u w i r out k z} (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z))
    {gs} (front : Intake.Pending x (e.frame :: gs)) : Intake.Pending (Echo.machine z) gs :=
  (p.waiting ack).2 gs front

theorem rest {ptr m c cs last x y} (src : Scheduler.Active x ptr m)
    (inv : Invocation 16 64 ptr (maskFlag m) c) (yes : c.output.regs 20 = 1)
    (pick : Scheduler.Pick x y m c)
    (frag : Fragment 16 64 (c.output.mem Sys.Kernel.CUR) (Isa.upd (maskFlag m) c.owner 0) cs last) :
    Scheduler.Table y (Sys.Kernel.rec c.owner) (Scheduler.unmark (y.r 13) c.owner) ∧
    Fragment 16 64 (Sys.Kernel.rec c.owner) (maskFlag (Scheduler.unmark (y.r 13) c.owner)) cs last := by
  rw [← src.mask] at inv
  have small : x.r 13 < 2^16 := src.mask.symm ▸ src.small
  obtain ⟨cur, table, _⟩ := Advance.advance_table src.index small inv yes pick
  rw [cur, ← Scheduler.unmark_flags src.small, ← pick.mask] at frag
  exact ⟨table, frag⟩

#print axioms active
#print axioms tail
#print axioms rest
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
