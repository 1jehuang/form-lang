import FormLang.Architecture.ServiceResidentAdvanceFunding
import FormLang.Architecture.ServiceResidentAdvanceSerial
import FormLang.Architecture.ServiceResidentAdvanceFollowing
import FormLang.Architecture.ServiceResidentAdvanceAgenda
import FormLang.Architecture.ServiceResidentAdvanceCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- Zip the following invocations against the actual post-guard CPUs.
The shift is *inside* the batch, not on the flattened session. -/
theorem sweep {ram f nonce last x cs es z xs ops a k ptr}
    (s : Issue.Sweep ram f nonce last x cs es z xs ops a k)
    (index : ∃ i, i < 16 ∧ ptr = Sys.Kernel.rec i) (small : x.r 13 < 2^16)
    (frag : Fragment 16 64 ptr (maskFlag (x.r 13)) cs last) (no : last.output.regs 20 = 0) :
    Agenda es xs (successors cs last) := by
  induction s generalizing ptr with
  | idle => exact .nil
  | @hit x u v w b z m c cs e es n s t xs ops a j k _ pick owner _ atX paid rest ih =>
    cases frag with
    | step inv yes tail =>
      obtain ⟨cur,table,bound⟩ := advance_table index small inv yes pick
      have mask := (Echo.picked pick).1
      have upper := pick.slot
      rw [owner] at cur table bound upper
      rw [cur,← Scheduler.unmark_flags small,owner,← mask] at tail
      obtain ⟨q,cut,call,next⟩ := following rest tail no
      obtain ⟨_,_,delivery⟩ := paid.projected
      have ticket : Ticket u e q es := ⟨upper,mask.symm ▸ small,table,delivery.before.pending,
        call,next,serial paid rest,atX.2,funded paid rest⟩
      change Agenda (e::es) (u::xs) (cs ++ [last])
      rw [cut]
      refine .cons ticket ⟨[],(List.append_nil es).symm⟩ (ih ⟨_,upper,rfl⟩ ?_ ?_)
      · rw [Echo.completed paid]; exact bound
      · rw [Echo.completed paid]; exact tail

#print axioms sweep

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
