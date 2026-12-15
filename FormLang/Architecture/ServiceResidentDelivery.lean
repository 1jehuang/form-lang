import FormLang.Architecture.ServiceResidentRing
import FormLang.Architecture.ServiceResidentState
import FormLang.Architecture.ServiceResidentDispatchRegs
import FormLang.Architecture.ServiceResidentDispatchLive
import FormLang.Architecture.ServiceResidentPublish

/-! A selected row on the shared machine: decide on the received bytes, update
that bank, execute only paid work, clear the row, publish its post-balance,
then clear the register mask bit. Reply/ACK equality is a statement about
bytes, not guaranteed I/O. Each paid call takes its scratch, guest
frame and interrupt cuts from the inputs for that serial number. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident
open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)
open ServiceResidentPacked (clear cleared)
open Sys.KReady.Progress (Call)

abbrev Inputs := Nat → Preemption.Device

variable {ram : BootByteWalk.Bytes} {f : Inputs} {nonce n p m k j : Nat}
  {s t : Bank} {x y z : XSt} {fs : List Frame} {e : Entry} {es ds : List Entry}

/-- Only staging, the guest wrapper/interpreter, and the second reset with
readback. In particular a zero-cost decision need not be zero controller work. -/
structure Measured (x : XSt) (es : List Entry) (y : XSt) (k : Nat) : Prop where
  count : counter y = counter x + (es.filterMap work).length
  ticks : k ≤ 100*(es.map Entry.charge).sum + 4217*(es.filterMap work).length

theorem Measured.nil (eq : counter y = counter x) : Measured x [] y 0 := ⟨eq,Nat.zero_le _⟩

theorem Measured.append (a : Measured x es y k) (b : Measured y ds z j) :
    Measured x (es ++ ds) z (k+j) := by
  have := a.ticks; have := b.ticks
  constructor <;> simp only [List.filterMap_append,List.map_append,List.sum_append,
    List.length_append,b.count,a.count] <;> omega

theorem Measured.pre (h : Measured y es z k) (eq : counter y = counter x) :
    Measured x es z k := ⟨by rw [h.count,eq],h.ticks⟩

def publish (x : XSt) (i : Nat) := Publish.advance (clear x i)

def complete (x : XSt) (i : Nat) := Scheduler.advance (publish x i)

/-- The end state is computed from the very memory returned by the service.
The record and acknowledgement here refer to the physical publication cut. -/
structure Delivery (ram : BootByteWalk.Bytes) (f : Inputs) (nonce n : Nat) (s t : Bank)
    (fs : List Frame) (x : XSt) (e : Entry) (y : XSt) (k : Nat) : Prop where
  before : Live ram nonce n s (e.frame :: fs) x
  index : x.r 5 = e.frame.owner
  number : e.number = n+1
  limit : e.number < 2^64
  path : Admission.Run ram x e.frame.owner (f n) (Admission.choose x e.frame.owner)
    e.response y k
  post : Admission.Post s t e.frame x y e.response k
  selected : (Admission.choose x e.frame.owner).job = work e
  balance : e.post = t e.frame.owner
  clearSlot : ServiceResidentPacked.Cleared y (clear y e.frame.owner) e.frame.owner
  output : Publish.Post e t (clear y e.frame.owner) nonce

theorem Delivery.paid (d : Delivery ram f nonce n s t fs x e y k) {q : Request}
    (paid : work e = some q) :
    ServiceResidentCalls.Paid s e.frame q ∧ ServicePilotRecurring.Cleared y ∧
    (∀ a, 0x11b900 ≤ a → a < 0x11c100 → Scrub.Low.byte y a = 0) ∧
    ∃ c u v out count w, ServiceResidentStage.Handoff q (Admission.issue x e.frame.owner) c ∧
      Preemption.Invocation ram q c (f n) u v out count ∧
      ServiceResidentReset.Complete q (Admission.issue x e.frame.owner) c out w ∧
      y = ServicePilotRestoreRaw.raw w c.m.mem ∧ e.response = Guest.Low.Wrapper.response w ∧
      k = ServiceResidentStage.cost q.code.length + (count+3) + 4126 := by
  have choice : Admission.choose x e.frame.owner = .run q := by
    have hit := d.selected.trans paid
    cases eq : Admission.choose x e.frame.owner <;> simp [eq,Admission.Decision.job] at hit
    rw [hit]
  have clear := d.post.erasure _ choice
  have path := d.path
  rw [choice] at path
  exact ⟨(ServiceResidentCalls.work_iff d.post.ledger).mp paid, clear.1,clear.2.1,
    path.live⟩

theorem Delivery.skipped (d : Delivery ram f nonce n s t fs x e y k)
    (skip : work e = none) : y = Admission.issue x e.frame.owner ∧ k = 0 ∧
      (e.response = .rejected ∨ e.response = .cancelled) := by
  have path := d.path
  have no := d.selected.trans skip
  generalize Admission.choose x e.frame.owner = a at path no
  generalize e.response = r at path ⊢
  cases path with
  | reject => exact ⟨rfl,rfl,.inl rfl⟩
  | cancel => exact ⟨rfl,rfl,.inr rfl⟩
  | invoke => contradiction

private theorem posted (d : Delivery ram f nonce n s t fs x e y k)
    (gp : Scheduler.Table x p (Scheduler.unmark m e.frame.owner)) (mask : x.r 13 = m)
    (c : ServiceResidentPacked.Preserved y z e.frame.owner) (pending : Intake.Pending z fs)
    (out : Publish.Post e t z nonce) :
    Live ram nonce e.number t fs (Publish.advance z) ∧
    Scheduler.Active (Scheduler.advance (Publish.advance z)) p (Scheduler.unmark m e.frame.owner) := by
  obtain ⟨sp,mr,owner⟩ := d.path.caller
  have mem (a : Nat) (ne : a ≠ 0x11b400) (away : a < 0x11c100 ∨ 0x11d1f0 ≤ a) :=
    (out.frame a ne).trans (c.frame a away)
  have stack : (Publish.advance z).r RSP = y.r RSP := c.regs RSP
  refine ⟨⟨stack.trans (sp.trans d.before.sp),d.post.reenter.transport stack ?_,
    out.bank,pending.transport ?_,out.number,out.nonce,?_⟩,
    Scheduler.advance_active (gp.transport ?_) ?_ ?_⟩
  · intro a ha; exact mem _ (by omega) (by omega)
  · intro a lo _; exact out.frame _ (by omega)
  · have row := d.before.pending.rows e.frame (.head _)
    exact (d.path.fresh row.owner d.before.fresh).transport fun a ha => mem a (by omega) (by omega)
  · intro a ha
    unfold Scheduler.GP at ha
    exact (mem a (by omega) (by omega)).trans (d.post.slots _ (by omega))
  · exact (c.regs _).trans (mr.trans mask)
  · exact (c.regs _).trans (owner.trans d.index)

/-- The ledger and stack are live before the echo, not just after
consuming the ticket and clearing the mask. -/
theorem Delivery.atAck (d : Delivery ram f nonce n s t fs x e y k)
    (gp : Scheduler.Table x p (Scheduler.unmark m e.frame.owner)) (mask : x.r 13 = m) :
    Live ram nonce e.number t fs (publish y e.frame.owner) ∧
    Scheduler.Active (complete y e.frame.owner) p (Scheduler.unmark m e.frame.owner) := by
  have pending : Intake.Pending y (e.frame::fs) :=
    d.before.pending.transport (fun a lo _ => d.post.slots _ lo)
  exact posted d gp mask d.clearSlot.keep pending.pop d.output

#print axioms Delivery.atAck

theorem Delivery.next (d : Delivery ram f nonce n s t fs x e y k)
    (gp : Scheduler.Table x p (Scheduler.unmark m e.frame.owner)) (mask : x.r 13 = m) :
    Live ram nonce e.number t fs (complete y e.frame.owner) ∧
    Scheduler.Active (complete y e.frame.owner) p (Scheduler.unmark m e.frame.owner) := by
  have h := d.atAck gp mask
  exact ⟨h.1.transport (Scheduler.advance_frame _),h.2⟩

private theorem by_job (d : Admission.Decision) :
    Admission.increment d = d.job.toList.length ∧
    Admission.budget d = 100*ServiceResidentCalls.bytes d.job.toList + 4217*d.job.toList.length := by
  cases d <;> simp [Admission.increment,Admission.budget,Admission.Decision.job,ServiceResidentCalls.bytes]

private theorem measured {w : XSt} (frame : counter w = counter y)
    (d : Delivery ram f nonce n s t fs x e y k) (count : counter x ≤ n) :
    Measured x [e] w k := by
  obtain ⟨inc,amount⟩ := by_job (Admission.choose x e.frame.owner)
  rw [d.selected] at inc amount
  have one : [e].filterMap work = (work e).toList := by cases h : work e <;> simp [h]
  constructor
  · have small : counter x + 1 < W64 := by
      have := d.limit; have := d.number; unfold W64; omega
    rw [frame,d.post.count,one,inc,Nat.mod_eq_of_lt small]
    cases work e <;> rfl
  · rw [← ServiceResidentCalls.charged,one,← amount]
    exact d.post.ticks

theorem Delivery.measure (d : Delivery ram f nonce n s t fs x e y k) (count : counter x ≤ n) :
    Measured x [e] (complete y e.frame.owner) k := by
  have over (z : XSt) : counter (Scheduler.advance (Publish.advance z)) = counter z :=
    (Scheduler.advance_frame _).count.trans (Publish.frame z 0x117018 (by decide))
  exact measured ((over _).trans (d.clearSlot.keep.frame 0x117018 (by decide))) d count

/-- A wire step and room for one sequence number suffice. The post-balance,
service decision, caller preservation, slot clearance and published bytes
are proved, not extra operating assumptions. -/
theorem deliver (l : Live ram nonce n s (e.frame::fs) x) (idx : x.r 5 = e.frame.owner)
    (st : Step s e.frame e.response t) (num : e.number = n+1) (fit : e.number < 2^64)
    (balance : e.post = t e.frame.owner) (f : Inputs) :
    ∃ y k, Delivery ram f nonce n s t fs x e y k := by
  have row := l.pending.rows e.frame (.head _)
  obtain ⟨y,k,path,post⟩ := Admission.serve row l.held l.ready st l.sp l.fresh (f n)
  have c := cleared y e.frame.owner row.owner
  refine ⟨y,k,l,idx,num,fit,path,post,?_,balance,c,Publish.post row.owner balance num fit
    (post.after.transport ?_) ?_ ?_⟩
  · have eq := Admission.job row l.held st e.number
    rw [← balance] at eq
    exact eq
  · intro a lo hi; exact c.keep.frame _ (by omega)
  · exact (c.keep.frame _ (by decide)).trans ((post.ticket _ (by decide) (by decide)).trans l.seq)
  · exact (c.keep.frame _ (by decide)).trans ((post.ticket _ (by decide) (by decide)).trans l.boot)

#print axioms Delivery.paid
#print axioms Delivery.next
#print axioms deliver
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
