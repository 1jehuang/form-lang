import FormLang.Architecture.ServicePilotProbeStream
import FormLang.Architecture.ServicePilotRejectionBytes

namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Plan)
open ServicePilotWireWindow (Bytes)
open ServicePilotWirePoll (Status)
open ServicePilotFinalScan (Output)
open ServicePilotCapture (txBytes)
open ServicePilotCutBytes (tx_ops)
open ServicePilotWireCut (released replies)
open ServicePilotBootWindow (port offered)
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotSession (exchange plan)

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule} {plans : Plans}
  {s : Status} {bs : Bytes} {r : ServicePilotWirePoll.Result} {n d : Nat} {o : Output}

/-- Only exchange TX is counted, not the subsequent diagnostic. The receipts
come from the same charged run even if a reply was interrupted. -/
theorem Result.reply (h : Result ram x p b f plans s bs r mid y n d o) :
    ∃ es, ServicePilotProbeBoot.Run ram x p f plans es b mid y n d ∧
      (txBytes r.moved <+: ([77,65,73,76,10] ++ (replies 6 (committedReceipts port es)).flatten)) ∧
      (r.success → txBytes r.moved = [77,65,73,76,10] ++
        (replies 6 (committedReceipts port es)).flatten) := by
  cases h with
  | rejected reached bad => exact ⟨_,bad.run,reached.bytes.2,by intro no; contradiction⟩
  | @parsed dlg ps _ _ _ _ _ parsed =>
    cases ok : (exchange s dlg).success with
    | false =>
      obtain ⟨_,cut,_,bad⟩ := parsed.interrupted ok
      obtain ⟨_,_,_,_,_,_,_,_,balance,_⟩ :=
        ServicePilotInterrupted.interrupted_first parsed.wire ok cut
      exact ⟨_,bad.run,balance.sent,by intro no; contradiction⟩
    | true =>
      obtain ⟨run,done⟩ := parsed.completed ok
      have same := (released parsed.protocol.window 6 []).2
      rw [List.append_nil,replies,List.append_nil] at same
      refine ⟨offered ps,run,?_⟩
      rw [done.moved,plan,parsed.wire.2.2.2,tx_ops,same]
      exact ⟨List.prefix_refl _,fun _ => rfl⟩

#print axioms Result.reply

end FormLang.Architecture.ServicePilotProbeStream
