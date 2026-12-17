import FormLang.Architecture.ServiceResidentRefusalDefs
import FormLang.Architecture.ServiceResidentRefusalReady

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem publication {origin ram f nonce x e v bank fs}
    (a : Anchor origin x) (s : Transmit.Source ram f nonce x e v bank fs) : Armed origin v := by
  obtain ⟨_,_,_,_,_,b,_,_,d,_,_,_,pub,_⟩ := s.path
  obtain ⟨_,_,delivery⟩ := d.projected
  have regs := pub.path.regs
  rw [Answer.entry_cpu] at regs
  have mem : v.m.mem = (Controller.complete b e.frame.owner).m.mem := pub.memory
  have view : bytes v = bytes (Controller.complete b e.frame.owner) := by
    funext p
    unfold bytes Backend.X64.Scrub.Low.byte
    rw [mem]
  refine ⟨⟨?_, view.symm ▸ d.text a.text, ?_⟩, s.code, ?_, view.symm ▸ mapped d⟩
  · exact (d.saved a.saved).transport fun p _ _ => congrFun mem p
  · refine (regs 14 ?_ ?_ ?_ ?_).trans (d.caller.2.2.2.trans a.zero) <;> decide
  · refine (regs RSP ?_ ?_ ?_ ?_).trans (d.caller.1.trans delivery.before.sp) <;> decide

#print axioms publication
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
