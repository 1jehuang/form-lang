import FormLang.Architecture.ServicePilotCutRx

/-! On a failed TX, the device has committed the *whole* response even if
one or more of its bytes have not moved. Recover exactly the part of the
paid transcript that is still owed. This is a statement about logical
operations before the failure diagnostic, not delivery to a peer. -/
namespace FormLang.Architecture.ServicePilotCutTx
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet reply)
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotWireWindow (traffic framed Bytes)
open ServicePilotWireCut (sent replies released extend)
open ServicePilotWirePoll (ByteOp bytes ops hello)
open ServicePilotWireStop (Cut Reason)
open ServicePilotMailStop (start events)
open ServicePilotCapture (txBytes)

/-- This is the greeting and the replies already *earned* by polls. It
never contains a byte for a future input or for a short request body. -/
def owed (w : Words) (c : Cut) : Bytes :=
  [77,65,73,76,10] ++ (replies w.aSlots.toNat (committedReceipts (start w) (events w c))).flatten

variable {w t u : Words} {qs ps : List Packet} {rs : List (Nat × Response)}
  {p : Packet} {c : Cut} {n : Nat} {moved : List ByteOp} {bad : ByteOp}

private theorem receipt (acct : ServicePilotMailStop.Result n w c)
    (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (win : Window w c.paid rs u) : owed w c = [77,65,73,76,10] ++ (replies w.aSlots.toNat rs).flatten := by
  have eq : committedReceipts (start w) (events w c) = rs := by
    rw [committedReceipts,acct.log]
    exact (ServicePilotMailWindow.realizes win (Nat.le_trans acct.bound room)
      (Nat.le_trans acct.bound credit) small).2.2
  rw [owed,eq]

private theorem issued (front : Window w qs rs t) :
    txBytes (ops (traffic w.aSlots.toNat qs rs)) = (replies w.aSlots.toNat rs).flatten := by
  have same := (released front w.aSlots.toNat []).2
  rw [List.append_nil,replies,List.append_nil] at same
  rw [ServicePilotCutBytes.tx_ops,same]

private theorem partial_reply {r : Response}
    (acct : ServicePilotMailStop.Result n w ⟨qs,.missing p⟩)
    (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (front : Window w qs rs t) (last : Window t [p] [(0,r)] u) :
    owed w ⟨qs,.missing p⟩ = [77,65,73,76,10] ++
      (txBytes (ops (traffic w.aSlots.toNat qs rs)) ++ reply r u.aSlots.toUInt8) := by
  have paid := extend front last
  have fit : (qs ++ [p]).length ≤ n := acct.bound
  obtain ⟨_,_,other,_,_,eq,_⟩ := Sys.KServiceWindow.complete w (qs ++ [p])
    (Nat.le_trans fit room) (Nat.le_trans fit credit) small
  obtain ⟨_,rfl⟩ := paid.unique other
  rw [List.length_append,List.length_cons,List.length_nil] at eq
  have ticket : w.aSlots.toNat - qs.length - 1 = u.aSlots.toNat := by omega
  rw [receipt acct room credit small paid,(released front _ [(0,r)]).2,
      ServicePilotCutBytes.tx_ops,List.flatten_append,replies,replies,ticket]
  simp

private theorem tx_append (a b : List ByteOp) : txBytes (a ++ b) = txBytes a ++ txBytes b :=
  List.filterMap_append

private theorem tx_take (msg : Bytes) (i : Nat) :
    txBytes ((bytes (.tx msg)).take i) = msg.take i := by
  simp [txBytes,bytes,← List.map_take,Function.comp_def]

private theorem no_rx (msg : Bytes) (i : Nat) :
    txBytes ((bytes (.rx msg)).take i) = [] := by
  simp [txBytes,bytes,← List.map_take,Function.comp_def]

private theorem no_request (p : Packet) : txBytes (bytes (.rx (framed p))) = [] := by
  simp [txBytes,bytes,Function.comp_def]

/-- Before the diagnostic, precisely an unfinished TX leaves output due.
The whole greeting can still be missing. Once it was sent, at most one
three-byte reply is incomplete, and its debit is already final. -/
structure Balance (w : Words) (c : Cut) (moved : List ByteOp) (bad : ByteOp) : Prop where
  sent : txBytes moved <+: owed w c
  complete : txBytes moved = owed w c ↔ bad.1 = false
  missing : (owed w c).length - (txBytes moved).length ≤ if moved.length < 5 then 5 else 3

private theorem balance_of (tx : Bytes) (h : owed w c = txBytes moved ++ tx)
    (dir : tx = [] ↔ bad.1 = false)
    (small : tx.length ≤ if moved.length < 5 then 5 else 3) : Balance w c moved bad := by
  refine ⟨⟨tx,h.symm⟩,?_,?_⟩
  · rw [h,← dir]; simp
  · rw [h,List.length_append,Nat.add_sub_cancel_left]; exact small

private theorem hello_sent : txBytes (bytes hello) = [77,65,73,76,10] := rfl

theorem balance (loc : ServicePilotCutRx.Location w ps moved bad c)
    (acct : ServicePilotMailStop.Result n w c)
    (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    Balance w c moved bad := by
  rcases loc with ⟨i,rfl,lt,dir,rfl⟩ | ⟨qs,p,bs,us,t,r,v,here,_,front,last,rfl,loc⟩
  · let msg : Bytes := [77,65,73,76,10]
    have len : msg.length = 5 := rfl
    refine balance_of (msg.drop i) ?_ ?_ ?_
    · rw [receipt acct room credit small (.nil w),hello,tx_take]
      exact (List.take_append_drop i msg).symm
    · rw [List.drop_eq_nil_iff,len,dir]; simp [Nat.not_le.mpr lt]
    · have size : (bytes hello).length = 5 := rfl
      rw [List.length_drop,List.length_take,size,len,ite_eq_left (by omega)]; omega
  · rcases loc with ⟨i,_,rfl,dir,rfl⟩ | ⟨i,hi,rfl,dir,rfl⟩
    · refine balance_of [] ?_ (by simp [dir]) (by simp)
      have paid : Window w (Cut.paid ⟨qs,.short⟩) us t := by
        simpa [Cut.paid,Reason.extra] using front
      rw [receipt acct room credit small paid,tx_append,hello_sent,tx_append,no_rx,
        List.append_nil,List.append_nil,issued front]
    · let msg := reply r v.aSlots.toUInt8
      have len : msg.length = 3 := rfl
      refine balance_of (msg.drop i) ?_ ?_ ?_
      · rw [partial_reply acct room credit small front last,tx_append,hello_sent,tx_append,
          tx_append,no_request,List.nil_append,tx_take,List.append_assoc,List.append_assoc]
        exact congrArg (fun xs => _ ++ (_ ++ xs)) (List.take_append_drop i msg).symm
      · rw [dir,List.drop_eq_nil_iff,len]; simp
      · rw [List.length_drop,len]; split <;> omega

#print axioms balance

end FormLang.Architecture.ServicePilotCutTx
