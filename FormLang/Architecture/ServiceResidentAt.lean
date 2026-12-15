import FormLang.Architecture.ServiceResident
import FormLang.Architecture.ServiceResidentSweepCut

/-! Every occurrence in a completed capture has a physical publication
cut on the same execution. A different ACK or a failed poll is a statement
about that prefix, not an assumption that any later work completes. -/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs TurnRun Loop Delivery Measured AckCut publish)
open ServicePilotRecurring (counter)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {x y : XSt} {h : Header}
  {e : Entry} {es : List Entry} {bs : List Batch} {rs : List Round}
  {s u : State} {ops : List Traffic.Op} {k a : Nat} {input output : Bytes}

/-- The cost and ledger refer to the instant after the selected row was
cleared and the two-word account was updated, before the host echo. -/
structure Publication (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat)
    (initial : XSt) (es : List Entry) (ops : List Traffic.Op) (k : Nat) (e : Entry)
    (v : XSt) : Prop where
  dispatch : ∃ w z m c n before after rest j pre exchange early late,
    Scheduler.Mapped (Scheduler.spill .probe w) ∧ Scheduler.Pick w z m c ∧
    c.owner = e.frame.owner ∧ Delivery ram f nonce n before after rest z e v j ∧
    AckCut nonce pre e after v exchange ∧
    ops = early ++ exchange ++ late ∧ j ≤ k
  meter : ∃ pre post j, es = pre ++ e::post ∧ j ≤ k ∧
    Measured initial (pre ++ [e]) (publish v e.frame.owner) j
  ordered : ∃ early late, ops = early ++ Controller.published v e ++ late
  record : Publish.record (publish v e.frame.owner) e.frame.owner e.response = e.bytes nonce
  ticket : Publish.ack (publish v e.frame.owner) e.frame.owner = e.ack nonce

private theorem current {b : Batch} {r : Round} (run : TurnRun ram f h s x b r y k)
    (small : counter x ≤ s.count) (he : e ∈ (play s b).entries) :
    ∃ v, Publication ram f h.nonce x (play s b).entries
      (Traffic.intake b ++ Controller.receipts h.nonce (play s b).after.count (play s b).entries)
      k e v := by
  obtain ⟨pre,post,cut⟩ := List.append_of_mem he
  obtain ⟨_,c,_,w,z,v,m,n,before,after,j,l,tailOps,_,_,_,_,_,mp,p,i,d,_,op,_,work,ack,meter⟩ :=
    run.path.steps.at_entry cut
  have live := Controller.load run.valid run.cursor run.before run.table
  have bound : counter (Controller.intake x b) ≤ (Controller.intake x b).m.mem 0x11b400 := by
    rw [live.2.2,live.1.seq]; exact small
  refine ⟨v,⟨w,z,m,c,n,before,after,_,l,pre,_,Traffic.intake b,[],mp,p,i,d,ack,by rw [List.append_nil],by omega⟩,
    ⟨pre,post,j+l,cut,by omega,(meter bound).pre live.2.2⟩,?_,ack.reply,ack.ticket⟩
  refine ⟨Traffic.intake b ++ Traffic.exchange h.nonce pre,tailOps,?_⟩
  rw [op,Controller.published,ack.reply,ack.ticket]
  simp only [List.append_assoc]

private theorem around {v z : XSt} {pre post : List Entry} {early late : List Traffic.Op}
    {spent total : Nat} (a : Publication ram f h.nonce y es ops k e v)
    (p : Measured z pre y spent) (le : spent+k ≤ total) :
    Publication ram f h.nonce z (pre ++ es ++ post) (early ++ ops ++ late) total e v := by
  refine ⟨?_,?_,?_,a.record,a.ticket⟩
  · obtain ⟨w,u,m,c,n,s,t,fs,j,q,o,left,right,mp,pick,idx,d,ack,cut,bound⟩ := a.dispatch
    refine ⟨w,u,m,c,n,s,t,fs,j,q,o,early ++ left,right ++ late,mp,pick,idx,d,ack,?_,by omega⟩
    simp only [cut,List.append_assoc]
  · obtain ⟨l,r,j,cut,bound,meter⟩ := a.meter
    refine ⟨pre ++ l,r ++ post,spent+j,?_,by omega,?_⟩
    · simp only [cut,List.append_assoc,List.cons_append]
    · rw [List.append_assoc]; exact p.append meter
  · obtain ⟨l,r,eq⟩ := a.ordered
    exact ⟨early ++ l,r ++ late,by simp only [eq,List.append_assoc]⟩

private theorem locate (run : Loop ram f h s x bs rs es y ops a k)
    (small : counter x ≤ s.count) (he : e ∈ es) :
    ∃ v, Publication ram f h.nonce x es ops k e v := by
  induction run with
  | stop => contradiction
  | @turn s x y z b bs es r rs ops a j k turn tail ih =>
    cases List.mem_append.mp he with
    | inl front =>
      obtain ⟨v,atTurn⟩ := current turn small front
      have p := around (h := h) (pre := []) (post := es) (early := []) (late := ops)
        (total := j+k) atTurn (Measured.nil (x := x) rfl) (by omega)
      exact ⟨v,by simpa only [List.nil_append] using p⟩
    | inr later =>
      obtain ⟨v,atTail⟩ := ih turn.path.count later
      have p := around (h := h) (post := []) (late := []) (total := j+k)
        (early := Traffic.intake b ++ Controller.receipts h.nonce (play s b).after.count (play s b).entries)
        atTail turn.after.2.2 (Nat.le_refl _)
      exact ⟨v,by simpa only [List.append_nil] using p⟩


private theorem prefix_account {n m p q} (h : History n p [e] m q) :
    m = e.number ∧ q e.frame.owner = e.post := by
  cases h with | cons _ tail => cases tail; exact ⟨rfl,rfl⟩

private theorem debit (wire : Session input output h bs es u) {pre post : List Entry}
    (cut : es = pre ++ e::post) :
    es.take e.number = pre ++ [e] ∧
    e.post.fuel + ((owned e.frame.owner (pre ++ [e])).map Entry.charge).sum =
      (bank h.accounts e.frame.owner).fuel ∧
    e.post.epoch = (bank h.accounts e.frame.owner).epoch +
      ((owned e.frame.owner (pre ++ [e])).map fun a => Sys.KServiceLedger.tickets a.response).sum := by
  have hist := wire.history
  have eq : es = (pre ++ [e]) ++ post := by rw [List.append_assoc]; exact cut
  rw [eq] at hist
  obtain ⟨q,before,_⟩ := hist.split
  obtain ⟨_,_,last⟩ := before.split
  obtain ⟨num,balance⟩ := prefix_account last
  have price := before.accounting e.frame.owner
  rw [balance] at price
  refine ⟨?_,price⟩
  rw [eq,← num,Nat.zero_add,List.take_left]

/-- No per-site meter, access or response premise. The record can be
parsed with arbitrary unread bytes, and its owner has already paid for
exactly the first e.number decisions. Delivery.paid and Delivery.skipped
invert the selected path at this same cut. -/
theorem Execution.at_entry (run : Execution ram x f input output h bs es u rs y k)
    (he : e ∈ es) : ∃ v,
    Publication ram f h.nonce (Controller.start ram x h) es (Traffic.schedule h bs) k e v ∧
    (∀ tail, readReply (Publish.record (publish v e.frame.owner) e.frame.owner e.response ++ tail) =
      some (h.nonce,e.number,e.frame.owner,e.response,e.post,tail)) ∧
    (∀ tail, readTicket (Publish.ack (publish v e.frame.owner) e.frame.owner ++ tail) =
      some (h.nonce,e.number,e.frame.owner,tail)) ∧
    (let i := e.frame.owner
     let row := Admission.account Admission.bankLayout (publish v i) i
     let seen := owned i (es.take e.number)
     row = e.post ∧ row.fuel + (seen.map Entry.charge).sum = (bank h.accounts i).fuel ∧
       row.epoch = (bank h.accounts i).epoch + (seen.map fun a => Sys.KServiceLedger.tickets a.response).sum) ∧
    counter (publish v e.frame.owner) = ((es.take e.number).filterMap ServiceResidentCalls.work).length := by
  have zero : counter (Controller.start ram x h) = 0 := by
    have h := run.run.measure.count
    rw [run.invoked] at h
    omega
  obtain ⟨v,p⟩ := locate run.run.steps (zero ▸ Nat.zero_le _) he
  have whole := around (h := h) (pre := []) (post := []) (early := Traffic.startup h) (late := [])
    (total := k) p (Measured.nil rfl) (by simp)
  obtain ⟨pre,post,j,cut,_,bill⟩ := p.meter
  obtain ⟨prefixEq,amount⟩ := debit run.wire cut
  refine ⟨v,by simpa only [Traffic.schedule,List.nil_append,List.append_nil] using whole,?_,?_,?_,?_⟩
  · rw [p.record]; exact run.wire.reply_exact he
  · rw [p.ticket]; exact run.wire.ack_exact he
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ack,_⟩ := p.dispatch
    have row := (ack.bank _ (run.wire.channels _ he).1).trans ack.balance.symm
    dsimp only
    rw [row,prefixEq]; exact ⟨rfl,amount⟩
  · rw [prefixEq,bill.count,zero,Nat.zero_add]

#print axioms Execution.at_entry
end FormLang.Architecture.ServiceResident
