import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem text {origin n s st d irq lo q} (a : Renew.Ready origin n s)
    (p : Done.Choice st d irq s lo q) : Submit.Text q.base.m.mem := by
  apply Submit.Text.move (m := s.base.m.mem)
  · exact ⟨(a.armed.code 0x11e4c0 144 (by decide) (by decide)).trans (by rw [residentView.extract]; decide +kernel),
      (a.armed.code 0x11e784 129 (by decide) (by decide)).trans (by rw [residentView.extract]; decide +kernel)⟩
  · exact fun i h _ => p.mask.path.keep i (by unfold Mask.Away; omega)

theorem saved {origin n s st d irq lo q} (a : Renew.Ready origin n s)
    (p : Done.Choice st d irq s lo q) : Prologue.Saved origin (machine q) :=
  a.armed.saved.transport fun i h _ => p.mask.path.keep i (by unfold Mask.Away; omega)

#print axioms text
#print axioms saved

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
