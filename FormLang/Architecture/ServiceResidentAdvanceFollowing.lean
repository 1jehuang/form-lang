import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem following {ram f nonce last x cs es y xs ops a k ptr flags}
    (s : Issue.Sweep ram f nonce last x cs es y xs ops a k)
    (frag : Fragment 16 64 ptr flags cs last) (no : last.output.regs 20 = 0) :
    ∃ c, cs ++ [last] = c :: successors cs last ∧ Invocation 16 64 ptr flags c ∧ Next c es := by
  cases s with
  | idle _ _ =>
    cases frag with
    | stop inv => exact ⟨last, rfl, inv, no⟩
  | hit _ _ owner _ _ _ _ =>
    cases frag with
    | step inv yes _ => exact ⟨_, rfl, inv, yes, owner⟩

#print axioms following

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
