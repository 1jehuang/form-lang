import FormLang.Architecture.ServiceResidentRefusalDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem Armed.rebase {origin x y : XSt} (a : Armed origin x)
    (ram : y.m.mem = x.m.mem) (stack : y.r RSP = x.r RSP) (flag : y.r 14 = x.r 14) :
    Armed origin y := by
  have image : bytes y = bytes x := by funext q; simp only [bytes, Scrub.Low.byte, ram]
  exact ⟨⟨a.saved.transport (fun q _ _ => congrFun ram q), image.symm ▸ a.text,
    flag.trans a.zero⟩, ram.symm ▸ a.code, stack.trans a.sp, image.symm ▸ a.pages⟩

theorem Armed.tx {origin v st i out n t}
    (a : Armed origin v) (h : Transmit.Trail st n (Transmit.initial v i out) t) :
    Armed origin (Transmit.machine t) := by
  have frame := h.frame.2.2
  rw [Transmit.initial_machine] at frame
  apply a.rebase frame.1 <;> apply frame.2 <;> decide

#print axioms Armed.rebase
#print axioms Armed.tx

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
