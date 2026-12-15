import FormLang.Architecture.ServicePilotCutFront
import FormLang.Architecture.ServicePilotCutFinalHeader
import FormLang.Architecture.ServicePilotCutFinalPacket
import FormLang.Architecture.ServicePilotStopConverse

/-! A malformed candidate log does not imply that all its replies moved.
Locate a strict transfer cut even in the final rejected exchange. Only
received bytes determine the actual refusal and its paid packets. -/
namespace FormLang.Architecture.ServicePilotCutStopped
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet)
open ServicePilotWireWindow (Block Bytes)
open ServicePilotWirePoll (ByteOp ops bytes)
open ServicePilotWireCut (Stopped partialRx)
open ServicePilotWireStop (Cut Reason Refused)
open ServicePilotCutBytes (rxBytes)
open ServicePilotCutTx (Balance balance)
open ServicePilotPollStop (plan)

variable {n : Nat} {w : Words} {bs unread : Bytes} {c : Cut} {log : List Block}
  {moved tail : List ByteOp} {bad : ByteOp}

private theorem partial_ops (xs : Bytes) : ops (partialRx xs) = bytes (.rx xs) := by
  cases xs <;> simp [partialRx,ops,bytes]

/-- A blocked TX leaves part of the greeting or earned reply outstanding.
Even an intended bad echo need not have been read when a transfer fails. -/
theorem recover (wire : Stopped n w bs c log unread)
    (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (eq : plan log = moved ++ bad :: tail) :
    ∃ a, Refused n w (rxBytes moved) a ∧ a.paid <+: c.paid ∧ Balance w a moved bad := by
  obtain ⟨qs,why⟩ := c
  obtain ⟨bound,⟨rs,t,last,win,rfl,lastOk⟩,_⟩ := wire
  change qs.length < n at bound
  change ServicePilotWireCut.Last t why last unread at lastOk
  change ∃ a, Refused n w (rxBytes moved) a ∧ a.paid <+: (qs ++ why.extra) ∧ Balance w a moved bad
  rcases ServicePilotCutFront.split win bound room credit small eq with
    ⟨a,ref,paid,loc⟩ | ⟨here,rfl,frag⟩
  · have account := ServicePilotMailStop.realizes ref room credit small
    exact ⟨a,ref,paid.trans ⟨why.extra,rfl⟩,balance loc account room credit small⟩
  cases lastOk with
  | @short xs short =>
    rw [partial_ops] at frag
    obtain ⟨ref,tx⟩ := ServicePilotCutFinalHeader.recover win bound room credit small (.inl short) frag
    exact ⟨_,ref,List.prefix_refl _,tx⟩
  | @oversized lo hi _ over =>
    change bytes (.rx [lo,hi]) ++ [] = _ at frag
    rw [List.append_nil] at frag
    obtain ⟨ref,tx⟩ := ServicePilotCutFinalHeader.recover win bound room credit small
      (.inr ⟨lo,hi,rfl,over⟩) frag
    exact ⟨_,ref,List.prefix_refl _,tx⟩
  | missing out =>
    simp only [ops,List.flatMap_cons,List.flatMap_nil,List.append_nil] at frag
    obtain ⟨a,ref,paid,loc⟩ := ServicePilotCutFinalPacket.recover (here := here) (tail := tail)
      (bad := bad) win bound room credit small out (.inl frag)
    exact ⟨a,ref,paid,balance loc (ServicePilotMailStop.realizes ref room credit small) room credit small⟩
  | @wrong p r ticket e _ out _ =>
    obtain ⟨a,ref,paid,loc⟩ := ServicePilotCutFinalPacket.recover (here := here) (tail := tail)
      (bad := bad) win bound room credit small out (.inr ⟨e,frag⟩)
    exact ⟨a,ref,paid,balance loc (ServicePilotMailStop.realizes ref room credit small) room credit small⟩

/-- The failed transfer is never consumed, including one before a malformed
header. Unlike a complete window there may be no more peer input at all. -/
theorem remaining (wire : Stopped n w bs c log unread) (eq : plan log = moved ++ bad :: tail) :
    bs = rxBytes moved ++ (rxBytes (bad :: tail) ++ unread) := by
  have src : bs = rxBytes (plan log) ++ unread := by
    rw [plan,ServicePilotCutBytes.rx_ops]; exact wire.input
  rw [src,eq,rxBytes,List.filterMap_append,List.append_assoc]; rfl

#print axioms recover
#print axioms remaining
end FormLang.Architecture.ServicePilotCutStopped
