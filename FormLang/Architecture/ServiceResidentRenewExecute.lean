import FormLang.Architecture.ServiceResidentRenewCycle
import FormLang.Architecture.ServiceResidentRenewExact
import FormLang.Architecture.ServiceResidentRenewEdges
import FormLang.Architecture.ServiceResidentRenewFinal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
theorem Cycle.execute (h : Cycle r u w irq k b) (ie : Bool) :
    drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Notify.Final b := by
  cases h with
  | wire p =>
    obtain ⟨run, done⟩ := p.execute ie irq
    exact ⟨drive_prior run, done⟩
  | @later m s h q p a decision =>
    have pre := drive_prior (p.execute ie irq).1
    rw [hand a.ready.start.pc ie] at pre
    obtain ⟨run, done⟩ := decision.final ie
    refine ⟨?_, done⟩
    rw [drive_add]
    exact (congrArg (fun z : Option Notify.Phase => z.bind (drive origin ie u w irq (h + Done.extra q))) pre).trans (drive_post run)

theorem Cycle.unique (h : Cycle r u w irq k b) {m b'} (g : Cycle r u w irq m b') : k = m ∧ b = b' := by
  obtain ⟨run, done⟩ := h.execute false
  obtain ⟨other, final⟩ := g.execute false
  have eq := (exact_time other final k).2.1.mp ⟨_, run, done⟩
  subst m
  exact ⟨rfl, Option.some.inj (run.symm.trans other)⟩

#print axioms Cycle.execute
#print axioms Cycle.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
