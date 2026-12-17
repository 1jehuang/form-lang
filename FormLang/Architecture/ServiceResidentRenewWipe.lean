import FormLang.Architecture.ServiceResidentRenewView
import FormLang.Architecture.ServiceResidentRenewEdges
import FormLang.Architecture.ServiceResidentRenewState
import FormLang.Architecture.ServiceResidentRenewLive

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- At RET the returned AX selects the exact scrub budget for every replay. -/
theorem Decision.wipe_at {origin count u w irq s n t} (p : Decision origin count u w irq s n t)
    (ie : Bool) (pc : t.pc = 0x1003da) (i : Nat) (le : i ≤ Done.extra t) :
    ∃ ph, Slice origin count ie u w irq s (n+i) (Done.extra t-i) ph t := by
  obtain ⟨ok,cert,_⟩ := p.result.2 pc
  have flag : decide (t.ax = 1) = ok := by rw [cert.result]; cases ok <;> rfl
  rw [Done.extra, ite_eq_left pc, flag] at le ⊢
  obtain ⟨v,ran,_,pre,out,probes,stores⟩ := (cert.map.steps ie).cuts i le
  obtain ⟨mem,status,rx,_,replay⟩ := p.clock.path.effect
  refine ⟨Notify.post (.scrub t v),rfl,status,⟨rx,p.consumed⟩,p.output,mem,
    ⟨ok,i,Nat.add_sub_of_le le,pre,out,probes,stores⟩,?_⟩
  intro u' w' g a b c
  refine append (drive_post (Done.active_run (replay u' w' g a b c).run)) (drive_post ?_)
  simp only [Done.hand, pc, ite_true, Done.scrub_run, ran, Option.map_some]

#print axioms Decision.wipe_at
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
