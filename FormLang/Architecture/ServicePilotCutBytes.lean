import FormLang.Architecture.ServicePilotWireCut
import FormLang.Architecture.ServicePilotPollStop
import FormLang.Architecture.ServicePilotCapture
import FormLang.Architecture.ServicePilotMailStop

/-! Directional bytes of a stopped polling plan. The greeting is transmitted
before the log. Neither an unanswered read nor an unread suffix transfers a byte. -/
namespace FormLang.Architecture.ServicePilotCutBytes
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotMailExamples (serial)
open ServicePilotBootWindow (port)
open ServicePilotWireWindow (Block Bytes)
open ServicePilotWirePoll (ByteOp ops bytes)
open ServicePilotWireStop (Cut)
open ServicePilotWireCut (Stopped sent received replies)
open ServicePilotCapture (txBytes)

def rxBytes (xs : List ByteOp) : Bytes := xs.filterMap fun op => if op.1 then none else some op.2

private theorem discard (bs : Bytes) : bs.filterMap (fun _ => (none : Option UInt8)) = [] := by
  simp

theorem tx_ops (log : List Block) : txBytes (ops log) = (sent log).flatten := by
  unfold txBytes ops sent
  induction log with
  | nil => rfl
  | cons b log ih => cases b <;> simp [bytes,Function.comp_def,discard,ih]

theorem rx_ops (log : List Block) : rxBytes (ops log) = received log := by
  unfold rxBytes ops received
  induction log with
  | nil => rfl
  | cons b log ih => cases b <;> simp [bytes,Function.comp_def,discard,ih]

variable {bs unread : Bytes} {c : Cut} {log : List Block}

/-- A missing or wrong echo omits the final release, not the paid reply.
Use the actual mailbox events, including that last poll. -/
theorem tx (wire : Stopped 6 serial bs c log unread)
    (account : ServicePilotMailStop.Result 6 serial c) :
    txBytes (ServicePilotPollStop.plan log) = [77,65,73,76,10] ++
      (replies 6 (committedReceipts port (ServicePilotMailStop.events serial c))).flatten := by
  rw [ServicePilotPollStop.plan,tx_ops,port,committedReceipts,account.log]
  exact congrArg (fun rs => [77,65,73,76,10] ++ rs.flatten) wire.output

theorem rx (wire : Stopped 6 serial bs c log unread) :
    rxBytes (ServicePilotPollStop.plan log) ++ unread = bs := by
  rw [ServicePilotPollStop.plan,rx_ops]
  exact wire.input.symm

#print axioms rxBytes
#print axioms tx_ops
#print axioms rx_ops
#print axioms tx
#print axioms rx

end FormLang.Architecture.ServicePilotCutBytes
