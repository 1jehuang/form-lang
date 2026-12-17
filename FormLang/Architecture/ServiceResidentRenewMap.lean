import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open ServiceResidentWipe Mask
theorem certify {x count s} {v : S} {ok : Bool} (a : Ready x count s)
    (m : Mask.Keeps s.base v.base) (ax : v.ax = if ok then 1 else 0) :
    ServiceResidentBus.Certified (machine v) 0x1003da ok (ServiceResidentWipe.Scrub.cost ok) := by
  apply ServiceResidentBus.certify
  refine ⟨Scrub.ret_link (w := machine v) (clean := ok) ?_ ax, ?_⟩
  · apply Scrub.Text.move a.armed.text
    intro p site
    unfold Scrub.Site at site
    exact m p (by unfold Away; omega)
  · apply ready_frame a.armed.pages
    intro p off
    unfold Written Scanned at off
    change Prime.image v.base.m.mem p = Prime.image s.base.m.mem p
    unfold Prime.image
    rw [m _ (by unfold Away; omega)]

#print axioms certify

theorem Ready.close {x count s st d f n t ok} (a : Ready x count s) (p : Done.Flow st d f n s t)
    (pc : t.pc = 0x1003da) (ax : t.ax = if ok then 1 else 0)
    (callee : ServiceResident.Callee x (machine t)) : Done.End x st d f s n t ok := by
  have m := certify (ok := ok) a p.effect.1 ax
  have c := m.steps false
  obtain ⟨_,out,z,df,ie,words⟩ := c.output
  exact ⟨p.clock (.inl pc),pc,ax,callee,m,fun _ => Done.link (Done.active_run p.run) (Done.cleaned pc m).1,
    out,c.cleared.1,c.cleared.2,⟨z,df,ie⟩,words⟩

#print axioms Ready.close
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
