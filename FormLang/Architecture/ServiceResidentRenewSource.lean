import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem text {m} (c : Code m) : Done.Text m := by
  constructor
  all_goals
    rw [c _ _ (by decide) (by decide), residentView.extract]
    decide +kernel

theorem Ready.source {x count s st d f n v} (a : Ready x count s)
    (p : Mask.Path st d f n s v) : Done.Text v.base.m.mem ∧
    Done.Content v.base.m.mem count ∧ Mask.Text v.base.m.mem ∧ Prologue.Saved x v.base := by
  have keep := p.keep
  obtain ⟨code, content⟩ := Done.preserve (text a.armed.code) a.content keep
  exact ⟨code, content, Mask.Text.keep (Refusal.mask_text a.armed.code) keep,
    a.armed.saved.transport (fun addr lo _ => keep addr (by unfold Mask.Away; omega))⟩

#print axioms text
#print axioms Ready.source
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
