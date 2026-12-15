import FormLang.Architecture.ServicePilotFullOffsets

/-! Account for maximum-size transfers from the certified receipt prefix.
Cancellations advance the epoch but consume neither guest fuel nor a call. -/
namespace FormLang.Architecture.ServicePilotFullDebit
open Backend.X64 (XSt)
open BootByteWalk (Bytes)
open Sys.KService
open Sys.KServiceSession (Frame Step)
open Sys.KServiceLedger (tickets)
open Sys.KServiceMailbox
open ServicePilotMailExamples (serial maximum maximum_receipts)
open ServicePilotBootWindow (Prefix port offered exchange)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotMailStop (events final Result)
open ServicePilotWireStop (Cut)
open ServicePilotWirePoll (ByteOp)
open ServicePilotMailbox (admission bank calls replies fuel)
open ServicePilotMailAdmission (invoked)

private def used (rs : List (Nat × Response)) := ((rs.map Prod.snd).filter invoked).length
private def advances (rs : List (Nat × Response)) := (rs.map fun p => tickets p.2).sum

private theorem step {s f r t} (h : Step s f r t) (owner : f.owner = 0)
    (size : f.packet.length = 268) :
    (t 0).epoch = (s 0).epoch + tickets r ∧
    (t 0).fuel + (if invoked r then 256 else 0) = (s 0).fuel := by
  cases ok : f.decode with
  | none => obtain ⟨rfl,rfl⟩ := h.malformed_unchanged ok; exact ⟨rfl,rfl⟩
  | some q =>
    obtain ⟨own,_,enc⟩ := Wire.decode_iff.mp ok
    have zero := own.trans owner
    rw [← enc] at size
    change q.code.length + 12 = 268 at size
    have len : q.code.length = 256 :=
      Nat.add_right_cancel (show q.code.length + 12 = 256 + 12 from size)
    have e := h.valid ok
    simp only [applyOne,Prod.mk.injEq] at e
    simp only [e.1,e.2,zero,↓reduceIte]
    unfold dispatch
    split
    · exact ⟨rfl,rfl⟩
    split
    · exact ⟨rfl,rfl⟩
    split
    · exact ⟨rfl,rfl⟩
    next enough =>
      have fit : q.code.length ≤ (s 0).fuel := Nat.le_of_not_gt (fun a => enough (.inr a))
      rw [len] at fit ⊢
      cases Sys.KInvoke.engine q.input q.code <;> exact ⟨rfl,Nat.sub_add_cancel fit⟩

private theorem account {s fs rs t} (h : Sys.KServiceSession.Run s fs rs t)
    (full : ∀ f ∈ fs, f.owner = 0 ∧ f.packet.length = 268) :
    (t 0).epoch = (s 0).epoch + advances rs ∧ (t 0).fuel + 256 * used rs = (s 0).fuel := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s f r t fs rs u first _ ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp full
    obtain ⟨ep,gas⟩ := step first one.1 one.2
    obtain ⟨ep',gas'⟩ := ih rest
    constructor
    · change (u 0).epoch = (s 0).epoch + (tickets r + advances rs)
      rw [ep',ep,Nat.add_assoc]
    · have merge : 256 * used ((f.owner,r) :: rs) =
          256 * used rs + (if invoked r then 256 else 0) := by
        cases flag : invoked r <;> simp [used,flag,Nat.mul_succ]
      rw [merge,← Nat.add_assoc,gas',gas]

variable {c : Cut} {ram : Bytes} {x w mid y : XSt} {f : Schedule} {k l : Nat}

private theorem receipts (hp : c.paid <+: maximum) (acct : Result 6 serial c) :
    let rs := committedReceipts port (events serial c)
    used rs = min 2 c.paid.length ∧ advances rs = min 2 c.paid.length + (c.paid.length - 2) / 2 := by
  obtain ⟨u,ex⟩ := exchange (ps := maximum) rfl
  obtain ⟨t,pre,_⟩ := ex.window.cut c.paid.length
  have take : maximum.take c.paid.length = c.paid := by
    obtain ⟨xs,h⟩ := hp
    rw [← h,List.take_left]
  rw [take] at pre
  have log := (ServicePilotMailWindow.realizes pre acct.bound acct.bound (by decide)).2.2
  have eq : committedReceipts port (events serial c) =
      (committedReceipts port (offered maximum)).take c.paid.length := by
    change committedReceipts (ServicePilotMailStop.start serial) _ = _
    rw [committedReceipts,acct.log]
    exact log
  have table : ∀ i : Fin 7,
      let rs := (committedReceipts port (offered maximum)).take i.val
      used rs = min 2 i.val ∧ advances rs = min 2 i.val + (i.val - 2) / 2 := by
    unfold port offered
    rw [maximum_receipts]
    decide +kernel
  rw [eq]
  exact table ⟨_,Nat.lt_succ_of_le acct.bound⟩

structure Balances (c : Cut) (y : XSt) (n : Nat) : Prop where
  count : counter y = 4 + min 2 n
  fuel : ServicePilotMailbox.fuel (final serial c) = 512 - 256 * n
  ownerFuel : (final serial c).words.aFuel.toNat = 512 - 256 * n
  epoch : (final serial c).words.aEpoch.toNat = min 2 n + (n - 2) / 2
  slots : (final serial c).words.slots.toNat = 6 - n
  credit : (final serial c).words.aSlots.toNat = 6 - n

private theorem remaining {n available : Nat}
    (paid : available + 256 * min 2 n = 512) : available = 512 - 256 * n := by omega

theorem paid (hp : c.paid <+: maximum) (acct : Result 6 serial c)
    (h : Prefix ram x f (events serial c) w mid y k l) : Balances c y c.paid.length := by
  obtain ⟨count,ticks⟩ := receipts hp acct
  have size := congrArg List.length (ServicePilotMailbox.ordered port (events serial c)).2
  have answer : replies port (events serial c) =
      ((committedReceipts port (events serial c)).map Prod.snd).filter invoked := by
    rw [committedReceipts,List.map_map,List.filter_map]; rfl
  rw [List.length_map,answer] at size
  have admitted := admission port (events serial c)
  have full : ∀ f ∈ committedFrames port (events serial c), f.owner = 0 ∧ f.packet.length = 268 := by
    change ∀ f ∈ committedFrames (ServicePilotMailStop.start serial) _, _
    rw [acct.frames]
    intro frame mem
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp mem
    have sizes : maximum.map (fun q => q.val.length) = List.replicate 6 268 := by decide +kernel
    have m := List.mem_map_of_mem (f := fun q => q.val.length) (hp.subset hp')
    rw [sizes] at m
    exact ⟨rfl,(List.mem_replicate.mp m).2⟩
  obtain ⟨ep,gas⟩ := account admitted.run full
  rw [ticks] at ep
  rw [count] at gas
  change (final serial c).words.aEpoch.toNat = 0 + _ at ep
  change (final serial c).words.aFuel.toNat + _ = 512 at gas
  have peer := admitted.fuel 1
  change (final serial c).words.bFuel.toNat + _ = 0 at peer
  have g : (final serial c).words.slots.toNat + c.paid.length = 6 := acct.slots
  have a : (final serial c).words.aSlots.toNat + c.paid.length = 6 := acct.credit
  have owner := remaining gas
  refine ⟨h.count.trans (congrArg (4 + ·) (size.symm.trans count)),?_,owner,
    ep.trans (Nat.zero_add _),Nat.eq_sub_of_add_eq g,Nat.eq_sub_of_add_eq a⟩
  rw [fuel,(Nat.eq_zero_of_add_eq_zero peer).1,Nat.add_zero,owner]

theorem offsets {moved : List ByteOp} {bad : ByteOp}
    (loc : ServicePilotCutRx.Location serial maximum moved bad c)
    (hp : c.paid <+: maximum) (acct : Result 6 serial c)
    (h : Prefix ram x f (events serial c) w mid y k l) :
    Balances c y ((moved.length - 5 + 4) / 274) := by
  rw [← (ServicePilotFullOffsets.offsets loc).2.1]
  exact paid hp acct h

end FormLang.Architecture.ServicePilotFullDebit
