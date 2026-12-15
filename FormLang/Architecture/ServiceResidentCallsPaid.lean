import FormLang.Architecture.ServiceResidentCallsLive
import FormLang.Sys.KResidentProof

/-! Match admitted native calls to the exact resident oracle entries. Ingress
trusts the frame owner, decoding and sequential accounting of `KResident`.
The bank is a separate projection, not stored in the native guest heap. No
C dispatch, serial I/O, acknowledgements or scheduler instructions are run by
this transfer. The native state and schedule index advance only on a paid
request, including invalid code and programs with zero length. -/
namespace FormLang.Architecture.ServiceResidentCalls
open Backend.X64 Sys.KService Sys.KServiceSession
open Sys.KResident (Entry State Store Batch Session bank)
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open Guest.Low.Wrapper (response)
open ServiceResidentImage (check parts)

/-- A pre-state test, independent of the oracle response. `admit` checks
matching non-exhausted epoch, no cancellation, length cap and affordability. -/
def Paid (s : Bank) (p : Frame) (q : Request) : Prop :=
  p.decode = some q ∧ Sys.KTrace.admit (s p.owner) q

def ran : Response → Bool
  | .rejected | .cancelled => false
  | .invalid | .result _ => true

/-- Two independently observable projections of a completed log. -/
def work (e : Entry) := if ran e.response then e.frame.decode else none
def reply (e : Entry) := if ran e.response then some e.response else none

private theorem dispatch_cases (a : Account) (q : Request) :
    let out := dispatch Sys.KInvoke.engine a q
    ((out.1 = .rejected ∨ out.1 = .cancelled) ∧ Sys.KTrace.admit a q = false) ∨
    (Sys.KTrace.admit a q ∧ out = (expected q,⟨a.epoch+1,a.fuel-q.code.length⟩)) := by
  dsimp only
  unfold dispatch Sys.KTrace.admit
  split
  · exact .inl ⟨.inl rfl,decide_eq_false (by omega)⟩
  split
  · next cancel => exact .inl ⟨.inr rfl,decide_eq_false (by simp [cancel])⟩
  next noCancel =>
    split
    · exact .inl ⟨.inl rfl,decide_eq_false (by omega)⟩
    · exact .inr ⟨decide_eq_true ⟨by omega,by omega,by simpa using noCancel,by omega,by omega⟩,rfl⟩

private theorem classify {s t : Bank} {p : Frame} {r : Response} (step : Step s p r t) :
    ((r = .rejected ∨ r = .cancelled) ∧ ∀ q, ¬ Paid s p q) ∨
    ∃ q, Paid s p q ∧ r = expected q ∧
      t p.owner = ⟨(s p.owner).epoch+1,(s p.owner).fuel-q.code.length⟩ := by
  cases d : p.decode with
  | none => exact .inl ⟨.inl (step.malformed_unchanged d).1,by simp [Paid,d]⟩
  | some q =>
    have same : (r,t p.owner) = dispatch Sys.KInvoke.engine (s p.owner) q := by
      have pair := congrArg (fun w : Response × Bank => (w.1,w.2 p.owner)) (step.valid d)
      simp only [applyOne,(Frame.bounds d).1,ite_true] at pair
      exact pair
    have guard := dispatch_cases (s p.owner) q
    rw [← same] at guard
    rcases guard with ⟨skip,no⟩ | ⟨yes,eq⟩
    · refine .inl ⟨skip,?_⟩
      rintro v ⟨found,ok⟩
      cases Option.some.inj (found.symm.trans d)
      rw [no] at ok
      contradiction
    · exact .inr ⟨q,⟨d,yes⟩,Prod.mk.inj eq⟩

private theorem ran_expected (q : Request) : ran (expected q) := by
  unfold expected
  cases Sys.KInvoke.engine q.input q.code <;> rfl

/-- The log projection cannot hide an affordable request or manufacture a
call from a rejected or cancelled one. The right side uses no reply field. -/
theorem work_iff {s t : Bank} {e : Entry} {q : Request} (step : Step s e.frame e.response t) :
    work e = some q ↔ Paid s e.frame q := by
  rcases classify step with ⟨reason,no⟩ | ⟨v,paid,actual,_⟩
  · rcases reason with eq | eq <;> simp [work,eq,ran,no q]
  · rw [work,actual,ite_eq_left (ran_expected v),paid.1]
    constructor
    · intro eq; cases Option.some.inj eq; exact paid
    · exact fun h => paid.1.symm.trans h.1

/-- Synchronous alignment with the resident steps. A skip cannot consume
native work or alter even a single machine register. An invocation records
its own debit and reads its reply from that same raw returned machine. -/
inductive Transfer (b : ByteArray) (ram : Bytes) (f : Schedule) :
    Nat → XSt → Bank → List Entry → Bank → XSt → Nat → Prop where
  | nil {i x s} (live : Live b ram x) : Transfer b ram f i x s [] s x 0
  | skip {i x s t es u z m} {e : Entry} (step : Step s e.frame e.response t)
      (post : e.post = t e.frame.owner) (denied : ∀ q, ¬ Paid s e.frame q)
      (reason : e.response = .rejected ∨ e.response = .cancelled)
      (more : Transfer b ram f i x t es u z m) : Transfer b ram f i x s (e::es) u z m
  | invoke {i x s t q y n es u z m} {e : Entry} (step : Step s e.frame e.response t)
      (post : e.post = t e.frame.owner) (paid : Paid s e.frame q)
      (debit : e.post = ⟨(s e.frame.owner).epoch+1,(s e.frame.owner).fuel-q.code.length⟩)
      (call : Round b ram (f i) x q y n) (answer : e.response = response y)
      (more : Transfer b ram f (i+1) y t es u z m) : Transfer b ram f i x s (e::es) u z (n+m)

variable {b : ByteArray} {ram : Bytes} {f : Schedule} {i j k n : Nat} {x y z : XSt}
  {s u : Bank} {es : List Entry}

/-- Construct native witnesses, without requiring any pre-existing guest
trace, for all resident steps beginning at any live invocation boundary. -/
theorem Transfer.total (ok : ServicePilotRetirement.Checks b) (f : Schedule) (i : Nat)
    (live : Live b ram x) (t : Sys.KResident.History j s es k u) :
    ∃ y n, Transfer b ram f i x s es u y n := by
  induction t generalizing i x with
  | nil => exact ⟨_,_,.nil live⟩
  | cons step _ ih =>
    rcases classify step with ⟨reason,no⟩ | ⟨q,paid,expectedEq,debit⟩
    · obtain ⟨_,_,rest⟩ := ih i live
      exact ⟨_,_,.skip step rfl no reason rest⟩
    · obtain ⟨_,_,call⟩ := Round.total ok live (f i) (of_decide_eq_true paid.2).2.2.2.1
      have post := call.returned ok
      obtain ⟨_,_,rest⟩ := ih (i+1) post.live
      exact ⟨_,_,.invoke step rfl paid debit call (expectedEq.trans post.answer.symm) rest⟩

private theorem answered {e : Entry} {q : Request} (req : work e = some q)
    (answer : e.response = response y) : reply e = some (response y) := by
  unfold work at req
  unfold reply
  split at req
  · next yes => rw [ite_eq_left yes,answer]
  · contradiction

theorem Transfer.history (t : Transfer b ram f i x s es u y n) :
    History b ram f i x (es.filterMap work) (es.filterMap reply) y n := by
  induction t with
  | nil live => exact .nil live
  | skip _ _ _ reason _ ih =>
    rcases reason with eq | eq <;> simpa [work,reply,eq,ran] using ih
  | invoke step _ paid _ call answer _ ih =>
    have req := (work_iff step).2 paid
    rw [List.filterMap_cons,req,List.filterMap_cons,answered req answer]
    exact .cons call ih

private theorem Transfer.start (t : Transfer b ram f i x s es u y n) : Live b ram x := by
  induction t with
  | nil live => exact live
  | skip _ _ _ _ _ ih => exact ih
  | invoke _ _ _ _ call _ _ _ => exact call.live

/-- Cut at *any* frame boundary, not just a turn or native invocation.
The suffix starts at both the current bank and the returned raw machine. -/
theorem Transfer.split {pre tail : List Entry}
    (t : Transfer b ram f i x s (pre ++ tail) u y n) :
    ∃ mid v a c, Transfer b ram f i x s pre v mid a ∧
      Transfer b ram f (i+(pre.filterMap work).length) mid v tail u y c ∧ n = a+c := by
  induction pre generalizing i x s n with
  | nil => exact ⟨x,s,0,n,.nil t.start,t,(Nat.zero_add _).symm⟩
  | cons e es ih =>
    cases t with
    | skip step post no reason more =>
      have skip : work e = none := by rcases reason with eq | eq <;> simp [work,eq,ran]
      obtain ⟨_,_,_,_,l,r,eq⟩ := ih more
      simp only [List.filterMap_cons,skip]
      exact ⟨_,_,_,_,.skip step post no reason l,r,eq⟩
    | invoke step post paid debit call answer more =>
      have req := (work_iff step).2 paid
      obtain ⟨_,_,_,_,l,r,rfl⟩ := ih more
      simp only [List.filterMap_cons,req,List.length_cons]
      rw [show i+((es.filterMap work).length+1) = i+1+(es.filterMap work).length by omega]
      exact ⟨_,_,_,_,.invoke step post paid debit call answer l,r,(Nat.add_assoc _ _ _).symm⟩

/-- A rejected or cancelled entry has no native call, no guest instruction
cost and exactly the same continuation state, even across cancellation's
epoch update. -/
theorem Transfer.at_skip {pre tail : List Entry} {e : Entry}
    (t : Transfer b ram f i x s (pre ++ e::tail) u y n)
    (reason : e.response = .rejected ∨ e.response = .cancelled) :
    ∃ mid v w a c, Transfer b ram f i x s pre v mid a ∧
      Step v e.frame e.response w ∧ e.post = w e.frame.owner ∧ (∀ q, ¬ Paid v e.frame q) ∧
      Transfer b ram f (i+(pre.filterMap work).length) mid w tail u y c ∧ n = a+c := by
  obtain ⟨_,_,_,_,l,r,total⟩ := t.split
  cases r with
  | skip step post no _ more => exact ⟨_,_,_,_,_,l,step,post,no,more,total⟩
  | invoke step _ paid _ _ _ _ =>
    have found := (work_iff (e := e) step).2 paid
    rcases reason with eq | eq <;> simp [work,eq,ran] at found

/-- This is the same accounting measure used in `KResident.History.accounting`.
Charging zero does not by itself establish that a frame was skipped. -/
theorem charged (es : List Entry) : bytes (es.filterMap work) = (es.map Entry.charge).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases d : e.frame.decode <;> cases r : e.response <;>
      simp [bytes,work,ran,d,r,Entry.charge,Sys.KServiceLedger.charge] at ih ⊢ <;> omega

structure Replay (b : ByteArray) (ram : Bytes) (f : Schedule) (x : XSt) (s : Bank)
    (es : List Entry) (u : Bank) (y : XSt) (n : Nat) : Prop where
  transfer : Transfer b ram f 0 (initial b ram x) s es u y n
  calls : History b ram f 0 (initial b ram x) (es.filterMap work) (es.filterMap reply) y n
  result : Result b ram (initial b ram x) (es.filterMap work) (es.filterMap reply) y n
  count : counter y = (es.filterMap work).length % W64
  cost : n ≤ 95*(es.map Entry.charge).sum + 78*(es.filterMap work).length

theorem replay (h : check b) (ram : Bytes) (x : XSt) (f : Schedule)
    (t : Sys.KResident.History j s es k u) : ∃ y n, Replay b ram f x s es u y n := by
  obtain ⟨pages,_,_,ok,_⟩ := parts h
  obtain ⟨y,n,tr⟩ := Transfer.total ok f 0 (boot pages ram x) t
  have calls := tr.history
  have post := calls.result ok
  exact ⟨y,n,tr,calls,post,by rw [post.count,counter_zero h,Nat.zero_add],
    by rw [← charged]; exact post.cost.2.1⟩

theorem deliver (h : check b) (ram : Bytes) (x : XSt) (f : Schedule) (j : Nat)
    (xs : Store) (fs : List Frame) :
    let out := Sys.KResident.deliver j xs fs
    ∃ y n, Replay b ram f x (bank xs) out.1 (bank out.2) y n :=
  replay h ram x f (Sys.KResident.deliver_history j xs fs)

theorem play (h : check b) (ram : Bytes) (x : XSt) (f : Schedule) (a : State) (batch : Batch) :
    let t := Sys.KResident.play a batch
    ∃ y n, Replay b ram f x (bank a.accounts) t.entries (bank t.after.accounts) y n :=
  replay h ram x f (Sys.KResident.play_history a batch)

/-- One load over the entire capture, not one per turn. The oracle counts
all frames below 2^64, so the native subcount cannot wrap. -/
theorem session (h : check b) (ram : Bytes) (x : XSt) (f : Schedule)
    {src dst head batches last} (run : Session src dst head batches es last) :
    ∃ y n, Replay b ram f x (bank head.accounts) es (bank last.accounts) y n ∧
      counter y = (es.filterMap work).length ∧ counter y ≤ last.count := by
  obtain ⟨y,n,tr⟩ := replay h ram x f run.history
  have size : (es.filterMap work).length ≤ last.count := by
    rw [run.numbers.1]; exact List.length_filterMap_le _ _
  have eq := tr.count.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt size run.numbers.2.1))
  exact ⟨y,n,tr,eq,eq ▸ size⟩

/-- Select an actual answered entry, even after skipped frames or earlier
turns. Its serialized value comes from the very native return whose private
memory was erased, and the debited account belongs to this exact boundary. -/
theorem Replay.at_paid (h : check b) {src dst head batches last pre tail} {e : Entry} {q : Request}
    (run : Session src dst head batches (pre ++ e::tail) last)
    (p : Replay b ram f x (bank head.accounts) (pre ++ e::tail) (bank last.accounts) y n)
    (job : work e = some q) :
    let j := (pre.filterMap work).length
    ∃ prev next v w a k c,
      Transfer b ram f 0 (initial b ram x) (bank head.accounts) pre v prev a ∧
      Paid v e.frame q ∧ Step v e.frame e.response w ∧ e.post = w e.frame.owner ∧
      e.post = ⟨(v e.frame.owner).epoch+1,(v e.frame.owner).fuel-q.code.length⟩ ∧
      Round b ram (f j) prev q next k ∧ Returned b ram (f j) prev q next k ∧
      Transfer b ram f (j+1) next w tail (bank last.accounts) y c ∧ n = a+(k+c) ∧
      ∀ rest, Sys.KResident.readReply (e.bytes head.nonce ++ rest) =
        some (head.nonce,e.number,e.frame.owner,response next,e.post,rest) := by
  have ok := (parts h).2.2.2.1
  obtain ⟨_,_,_,_,l,r,total⟩ := p.transfer.split
  rw [Nat.zero_add] at r
  cases r with
  | skip _ _ _ reason _ => rcases reason with eq | eq <;> simp [work,eq,ran] at job
  | invoke step post paid debit call answer more =>
    cases Option.some.inj (job.symm.trans ((work_iff step).2 paid))
    refine ⟨_,_,_,_,_,_,_,l,paid,step,post,debit,call,call.returned ok,more,total,?_⟩
    intro rest
    rw [← answer]
    exact run.reply_exact (by simp) rest

theorem oracle (h : check b) (ram : Bytes) (x : XSt) (f : Schedule) {src dst}
    (accepted : Sys.KResident.oracle src = some dst) :
    ∃ head batches es last y n, Session src dst head batches es last ∧
      Replay b ram f x (bank head.accounts) es (bank last.accounts) y n ∧
      counter y = (es.filterMap work).length ∧ counter y ≤ last.count := by
  obtain ⟨head,batches,es,last,run⟩ := Sys.KResident.oracle_iff.mp accepted
  obtain ⟨y,n,r⟩ := session h ram x f run
  exact ⟨head,batches,es,last,y,n,run,r⟩

#print axioms Transfer.total
#print axioms Transfer.history
#print axioms work_iff
#print axioms Transfer.at_skip
#print axioms deliver
#print axioms play
#print axioms Replay.at_paid
#print axioms oracle

end FormLang.Architecture.ServiceResidentCalls
