import FormLang.Architecture.ServiceResidentAdmissionRead
import FormLang.Architecture.ServiceResidentPreemption
import FormLang.Architecture.ServiceResidentCallsPaid

/-!
# Physical resident account transition

Start with the selected index and an already received packed slot. Project
normal supervisor word accesses, the successful alignment test, and the
checked fixed-form admission operands. Compare the resulting two stores
(one for cancellation, none for rejection) and the guest live-ins with the
wire step. No assumed response, guest path or decoded request is an input
to the projection. This does not model fetch of all controller instructions,
its temporary stack cells or UART transport. Only the paid Invoke body
allows the modeled IRQ cuts.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident
open ServiceResidentStage (Paid Ready)
open Scrub.Low (byte)
open ServicePilotRecurring (counter)

variable {s t : Bank} {x y : XSt} {i : Nat} {f : Frame} {q : Request} {r : Response}

def account (l : BankOps) (x : XSt) (i : Nat) : Account :=
  ⟨x.m.mem (l.epoch + 2^l.shift*i), x.m.mem (l.fuel + 2^l.shift*i)⟩

def Holds (s : Bank) (x : XSt) := ∀ i, i < 16 → account bankLayout x i = s i

theorem Holds.transport (h : Holds s x)
    (frame : ∀ a, 0x11b800 ≤ a → a < 0x11b900 → y.m.mem a = x.m.mem a) : Holds s y := by
  intro i hi
  rw [← h i hi]
  simp only [account,bankLayout]
  rw [frame _ (by omega) (by omega),frame _ (by omega) (by omega)]

inductive Decision where
  | reject
  | cancel
  | run (q : Request)

def decideRow (l : BankOps) (a : Account) : Option Request → Decision
  | none => .reject
  | some q =>
    if q.epoch = l.terminal ∨ q.epoch ≠ a.epoch then .reject
    else if q.cancel then .cancel
    else if a.fuel < q.code.length then .reject
    else .run q

def choose (x : XSt) (i : Nat) := decideRow bankLayout (account bankLayout x i)
  (parse slotLayout x i)

theorem parsed (row : Row x f) : parse slotLayout x f.owner = f.decode := by
  rw [← resident_slot]; exact guard_wire row

def Decision.result : Decision → Response
  | .reject => .rejected
  | .cancel => .cancelled
  | .run q => ServiceResidentCalls.expected q

def Decision.balance (a : Account) : Decision → Account
  | .reject => a
  | .cancel => ⟨a.epoch+1,a.fuel⟩
  | .run q => ⟨a.epoch+1,a.fuel-q.code.length⟩

def Decision.job : Decision → Option Request
  | .run q => some q
  | _ => none

/-- Once decode has succeeded, the reserved terminal value comparison
is equivalent to the mathematical upper bound, even for a malformed bank. -/
private theorem local_result (a : Account) (ok : Wire.Representable q) :
    let d := decideRow bankLayout a (some q)
    (d.result,d.balance a) = dispatch Sys.KInvoke.engine a q := by
  have fit := ok.1
  have small := ok.2
  have ticket : (q.epoch = bankLayout.terminal ∨ q.epoch ≠ a.epoch) ↔
      (q.epoch ≠ a.epoch ∨ a.epoch ≥ 2^64-1) := by unfold bankLayout; simp only; omega
  simp only [decideRow,ticket,dispatch,show ¬q.code.length > 256 by omega,false_or,gt_iff_lt]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem decision (row : Row x f) (held : Holds s x) (step : Step s f r t) :
    let d := choose x f.owner
    d.result = r ∧ ∀ j, t j = if j = f.owner then d.balance (s f.owner) else s j := by
  simp only [choose,parsed row,held _ row.owner]
  cases dec : f.decode with
  | none =>
    obtain ⟨rfl,rfl⟩ := step.malformed_unchanged dec
    exact ⟨rfl, fun j => by by_cases eq : j = f.owner <;> simp [Decision.balance,decideRow,eq]⟩
  | some q =>
    obtain ⟨own,fit,_⟩ := Frame.bounds dec
    have pair := step.valid dec
    simp only [applyOne,own,← local_result _ fit,Prod.mk.injEq] at pair
    exact ⟨pair.1.symm,congrFun pair.2⟩

/-- The two linked writes are independently addressed. A cancellation
uses its own store and leaves the old fuel word untouched. -/
def debit (l : BankOps) (x : XSt) (i : Nat) (d : Decision) : XSt :=
  let a := account l x i
  let offset := 2^l.shift*i
  match d with
  | .reject => x
  | .cancel => x.setM (l.cancelPut+offset) (a.epoch+l.cancelInc)
  | .run q => (x.setM (l.putEpoch+offset) (a.epoch+l.inc)).setM
      (l.putFuel+offset) (a.fuel-q.code.length)

private theorem paid_word (d : Decision) (i : Nat) (x : XSt) :
    account bankLayout (debit bankLayout x i d) i = d.balance (account bankLayout x i) := by
  cases d <;> simp (disch := omega) [debit,Decision.balance,account,bankLayout,X86.upd]

private theorem debit_frame (d : Decision) {p : Nat}
    (ne : p ≠ 0x11b800+16*i) (nf : p ≠ 0x11b808+16*i) :
    (debit bankLayout x i d).m.mem p = x.m.mem p := by
  cases d <;> simp [debit,bankLayout,X86.upd,ne,nf]

private theorem other_word (d : Decision) (x : XSt) {i j : Nat} (ne : j ≠ i) :
    account bankLayout (debit bankLayout x i d) j = account bankLayout x j := by
  change Account.mk ((debit bankLayout x i d).m.mem (0x11b800 + 16*j))
    ((debit bankLayout x i d).m.mem (0x11b808 + 16*j)) = _
  rw [debit_frame _ (by omega) (by omega),debit_frame _ (by omega) (by omega)]
  rfl

/-- Only live registers after payment. R9 is CUR modulo four at the
alignment test and R8B is the restored cancel flag. -/
def registers (a : SlotOps) (x : XSt) (i : Nat) : XSt :=
  let n := inner a x i
  let p := a.base+a.payloadStride*i
  ((((x.set 9 (Sys.Kernel.rec i % 4)).set 8 (byte x (p+a.flag))).set 10 n).set 11 n).set 1 p

def issue (x : XSt) (i : Nat) : XSt :=
  registers slotLayout (debit bankLayout x i (choose x i)) i

theorem linked (x : XSt) (i : Nat) : templates resident ∧ edges resident ∧
    let slot := slotOps resident
    let bank := bankOps resident
    let d := decideRow bank (account bank x i) (parse slot x i)
    choose x i = d ∧ issue x i = registers slot (debit bank x i d) i := by
  rw [resident_slot,resident_bank]
  exact ⟨resident_templates,resident_edges,rfl,rfl⟩

theorem frame (x : XSt) (hi : i < 16) (a : Nat) (away : a < 0x11b800 ∨ 0x11b900 ≤ a) :
    (issue x i).m.mem a = x.m.mem a := by
  rw [issue]
  exact debit_frame (choose x i) (i := i) (by omega) (by omega)

theorem row_byte (x : XSt) (hi : i < 16) (a : Nat) (lo : 0x11c100 ≤ a) :
    byte (issue x i) a = byte x a := by
  rw [byte,byte,frame x hi _ (by unfold cell; omega)]

theorem ready (h : Ready x) (hi : i < 16) : Ready (issue x i) := by
  refine h.transport ?_ (fun a ha => frame x hi a (by omega))
  rw [issue]
  cases choose x i <;> rfl

theorem saved_zero (x : XSt) (i : Nat) : (issue x i).r 9 = 0 := by
  change Sys.Kernel.rec i % 4 = 0
  unfold Sys.Kernel.rec Sys.Kernel.TT; omega

theorem store (row : Row x f) (held : Holds s x) (step : Step s f r t) :
    Holds t (issue x f.owner) := by
  intro j hj
  rw [(decision row held step).2,issue]
  change account bankLayout (debit bankLayout x f.owner (choose x f.owner)) j = _
  by_cases same : j = f.owner
  · subst j; rw [paid_word,held _ hj,ite_eq_left rfl]
  · rw [other_word _ _ same,held _ hj,ite_eq_right same]

private theorem decoded_run (run : choose x i = .run q) :
    parse slotLayout x i = some q ∧ q.cancel = false := by
  unfold choose decideRow at run
  split at run
  · contradiction
  · split at run
    · contradiction
    · split at run
      · contradiction
      · next h =>
        split at run
        · contradiction
        · cases run; exact ⟨by assumption,by simpa using h⟩

private theorem packet (ok : parse slotLayout x i = some q) :
    let a := 0x11c103+271*i
    q.code = read x (a+12) (inner slotLayout x i) ∧
    q.input = octet x (a+9) ∧ (q.cancel = false → byte x (a+8) = 0) := by
  simp only [parse] at ok
  split at ok
  · contradiction
  · split at ok
    · next h =>
      cases ok
      refine ⟨rfl,rfl,?_⟩
      intro no
      have lim : (octet x (0x11c103+271*i+8)).toNat ≤ 1 := h.2
      have diff : (octet x (0x11c103+271*i+8)).toNat ≠ 1 := by
        intro eq
        have eq' : octet x (0x11c103+271*i+8) = 1 := UInt8.toNat_inj.mp eq
        have contra : (octet x (0x11c103+271*i+8) == 1) = false := no
        simp [eq'] at contra
      rw [octet_nat] at lim diff
      omega
    · contradiction

private theorem inner_keep (x : XSt) (hi : i < 16) (d : Decision) :
    inner slotLayout (debit bankLayout x i d) i = inner slotLayout x i := by
  have keep (a : Nat) (ha : 0x11c100 ≤ a) : byte (debit bankLayout x i d) a = byte x a := by
    rw [byte,byte,debit_frame _ (by unfold cell; omega) (by unfold cell; omega)]
  simp only [inner,slotLayout]; rw [keep _ (by omega),keep _ (by omega)]

/-- The copy loop reads exactly the original unpadded bytes. In the paid
case the reloaded low R8 byte after reset must be the zero cancel flag. -/
theorem paid (row : Row x f) (run : choose x f.owner = .run q) :
    Paid f.owner q (issue x f.owner) ∧ (issue x f.owner).r 8 = 0 := by
  obtain ⟨ok,cancel⟩ := decoded_run run
  obtain ⟨payload,arg,flag⟩ := packet ok
  have hi := row.owner
  have small := (Frame.bounds ((parsed row).symm.trans ok)).2.1.2
  have size : inner slotLayout (debit bankLayout x f.owner (choose x f.owner)) f.owner = q.code.length := by
    rw [inner_keep x hi, payload, read_length]
  have ptr : (issue x f.owner).r 1 = 0x11c103+271*f.owner := rfl
  refine ⟨⟨size,size,ptr,hi,small,?_,?_⟩,?_⟩
  · rw [ptr,row_byte x hi _ (by omega),arg,octet_nat]
  · intro j hj
    have idx : j < inner slotLayout x f.owner := by rw [payload, read_length] at hj; exact hj
    have same := read_byte x (0x11c103+271*f.owner+12) _ _ idx
    rw [← payload,getElem?_pos q.code j hj] at same
    rw [ptr,row_byte x hi _ (by omega),Option.some.inj same,octet_nat]
  · change byte (issue x f.owner) (0x11c103+271*f.owner+8) = 0
    rw [row_byte x hi _ (by omega)]
    exact flag cancel

/-- The only path to a nonzero cost is the complete paid stage, guest,
return and readback on the issued state. No replacement bank or arena. -/
inductive Run (ram : BootByteWalk.Bytes) (x : XSt) (i : Nat) (device : Preemption.Device) :
    Decision → Response → XSt → Nat → Prop where
  | reject : Run ram x i device .reject .rejected (issue x i) 0
  | cancel : Run ram x i device .cancel .cancelled (issue x i) 0
  | invoke {q c u z out n y} :
      ServiceResidentStage.Handoff q (issue x i) c →
      Preemption.Invocation ram q c device u z out n →
      ServiceResidentReset.Complete q (issue x i) c out y →
      Run ram x i device (.run q) (Guest.Low.Wrapper.response y) (ServicePilotRestoreRaw.raw y c.m.mem)
        (ServiceResidentStage.cost q.code.length + (n+3) + 4126)

/-- The metric sums only the decoded staging, user steps including its
wrapper and the supervisor staging reset. It is not a full execution cost. -/
def budget : Decision → Nat
  | .run q => 100*q.code.length + 4217
  | _ => 0

def increment : Decision → Nat
  | .run _ => 1
  | _ => 0

structure Post (s t : Bank) (f : Frame) (x y : XSt) (r : Response) (k : Nat) : Prop where
  ledger : Step s f r t
  paidBefore : Holds t (issue x f.owner)
  after : Holds t y
  reenter : Ready y
  result : r = (choose x f.owner).result
  ticks : k ≤ budget (choose x f.owner)
  count : counter y = if increment (choose x f.owner) = 0 then counter x else (counter x+1)%W64
  slots : ∀ a, 0x11c100 ≤ a → y.m.mem a = x.m.mem a
  ticket : ∀ a, 0x11b020 ≤ a → a < 0x11b800 → y.m.mem a = x.m.mem a
  erasure : ∀ q, choose x f.owner = .run q → ServicePilotRecurring.Cleared y ∧
    (∀ a, 0x11b900 ≤ a → a < 0x11c100 → byte y a = 0) ∧ y.r 8 = 0


variable {ram : BootByteWalk.Bytes} {device : Preemption.Device} {d : Decision} {k : Nat}

private theorem run_result (path : Run ram x i device d r y k) :
    r = d.result ∧ k ≤ budget d ∧
    (∀ a, 0x11b020 ≤ a → a < 0x11b900 ∨ 0x11c100 ≤ a → y.m.mem a = (issue x i).m.mem a) := by
  cases path with
  | reject | cancel => exact ⟨rfl,Nat.le_refl _,fun _ _ _ => rfl⟩
  | @invoke q c u z out n y hand e result =>
    refine ⟨result.answer,?_,result.frame⟩
    have := e.cost.1
    simp only [budget,ServiceResidentStage.cost,ServiceResidentStage.copyCost]
    split <;> omega

private theorem maintained (hi : i < 16) (h : Ready x) (path : Run ram x i device d r y k) :
    Ready y ∧ counter y = if increment d = 0 then counter x else (counter x+1)%W64 := by
  have eq : counter (issue x i) = counter x := frame _ hi _ (by decide)
  cases path with
  | reject | cancel => exact ⟨ready h hi,eq⟩
  | invoke _ _ result => exact ⟨result.reenter,by rw [result.count,eq]; rfl⟩

theorem post (row : Row x f) (held : Holds s x) (h : Ready x) (step : Step s f r t)
    (path : Run ram x f.owner device (choose x f.owner) r y k) : Post s t f x y r k := by
  have bank := store row held step
  obtain ⟨answer,cost,keep⟩ := run_result path
  obtain ⟨live,count⟩ := maintained row.owner h path
  refine ⟨step,bank,bank.transport (fun a lo hi => keep _ (by omega) (.inl hi)),live,
    answer,cost,count,?_,?_,?_⟩
  · intro a lo
    exact (keep _ (by omega) (.inr lo)).trans (frame _ row.owner _ (by omega))
  · intro a lo hi
    exact (keep _ lo (by omega)).trans (frame _ row.owner _ (.inl hi))
  · intro q choice
    have flag := (paid row choice).2
    rw [choice] at path
    cases path with
    | invoke _ _ result =>
      refine ⟨result.erased,result.clean,?_⟩
      exact result.extra.trans (by rw [flag])

/-- Both refused rows and resumed jobs preserve a disabled B. Every
invoked guest also leaves an empty private arena before its reply. -/
theorem Run.fresh (path : Run ram x i device d r y k) (hi : i < 16) (l : Preemption.Fresh ram x) :
    Preemption.Fresh ram y := by
  have base : Preemption.Fresh ram (issue x i) := l.transport fun a ha => frame x hi a (by omega)
  cases path with
  | reject | cancel => exact base
  | invoke _ e result =>
    exact ⟨fun a lo top => (result.frame _ (by omega) (by omega)).trans (base.text a lo top),
      result.idle.trans e.idle,result.erased.arena⟩

/-- A caller reaching the packed-record projection need supply neither the
bank update, accepted request, argument registers nor an erasure witness.
The lease, caller program points and transport are outside this result. -/
theorem serve (row : Row x f) (held : Holds s x) (h : Ready x) (step : Step s f r t)
    (sp : x.r RSP = 0x11af90) (fresh : Preemption.Fresh ram x) (device : Preemption.Device) :
    ∃ y k, Run ram x f.owner device (choose x f.owner) r y k ∧ Post s t f x y r k := by
  suffices ∃ y k, Run ram x f.owner device (choose x f.owner) r y k by
    obtain ⟨y,k,path⟩ := this
    exact ⟨y,k,path,post row held h step path⟩
  have eq := (decision row held step).1
  rw [← eq]
  cases chosen : choose x f.owner with
  | reject => exact ⟨_,_,.reject⟩
  | cancel => exact ⟨_,_,.cancel⟩
  | run q =>
    have stack : (issue x f.owner).r RSP = 0x11af90 := by rw [← sp,issue]; cases choose x f.owner <;> rfl
    have live : Preemption.Fresh ram (issue x f.owner) :=
      fresh.transport fun a ha => frame x row.owner a (by omega)
    obtain ⟨c,u,z,out,n,y,hand,e,result⟩ := Preemption.invoke (paid row chosen).1
      (ready h row.owner) stack live (saved_zero _ _) device
    change ∃ y k, Run ram x f.owner device (.run q) (ServiceResidentCalls.expected q) y k
    rw [← result.answer]
    exact ⟨_,_,.invoke hand e result⟩

theorem job (row : Row x f) (held : Holds s x) (step : Step s f r t) (number : Nat) :
    (choose x f.owner).job = ServiceResidentCalls.work ⟨f,number,r,t f.owner⟩ := by
  have eq := (decision row held step).1
  simp only [ServiceResidentCalls.work]
  rw [← eq]
  cases chosen : choose x f.owner with
  | reject | cancel => rfl
  | run q =>
    have parsed' := (parsed row).symm.trans (decoded_run chosen).1
    have yes : ServiceResidentCalls.ran (ServiceResidentCalls.expected q) := by
      unfold ServiceResidentCalls.expected; cases Sys.KInvoke.engine q.input q.code <;> rfl
    simp only [Decision.job,Decision.result,yes,ite_true,parsed']

#print axioms linked
#print axioms serve
#print axioms job
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
