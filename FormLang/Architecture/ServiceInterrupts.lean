import FormLang.Architecture.BootExitToReset
import FormLang.Architecture.ServiceLifecycle

/-! # Interruption at the service boundary

Start at the normalized user interrupt, not at a promise of hardware delivery.
The timer bypasses trace. On a synchronous event the stack projection requires
trace to return with `Effect` (so a malformed exit that halts is not covered).
Assume non-nested execution, the supervisor identity hits below and a returning
EOI with no register/memory effects relevant to classification. As in
`ServiceLifecycle.run`, quota calls use staged ABI entries, not continuous
execution of intervening assembly. No progress assumption about UART or PIC.
-/
namespace FormLang.Architecture.ServiceInterrupts
open Backend.X64 BootInterrupt BootSerialAccess BootExitToReset Sys.KBootQuota
open BootPair (token)

variable {x y : XSt} {i : Bool} {b : ByteArray}

def vector (x : XSt) := x.m.mem (x.r RSP)
def budget (x : XSt) (i : Bool) := x.m.mem (token i + 40)

theorem routing (h : Incoming x i) : route (caller x) = .timer ↔ vector x = 32 := by
  have a := before h
  rw [route,a.sp,a.rest _ (.inr (Nat.le_refl _)),← h.sp]
  simp [vector]

/-- `y` is the actual input to classify. A timer has no trace obligation. -/
inductive Returns (x : XSt) (i : Bool) : XSt → Prop where
  | tick (t : route (caller x) = .timer) : Returns x i (caller x)
  | sync (s : route (caller x) = .synchronous)
      (ok : Receipt.route (BootTraceSample.sample x outer.ra) Receipt.branches ≠ .failed)
      {y} (effect : Effect i (caller x) y) : Returns x i y

private theorem returned (h : Incoming x i) (r : Returns x i y) : AtService i x y := by
  have a := before h
  cases r with
  | tick => exact a
  | sync _ _ r =>
    generalize caller x = u at r a
    refine ⟨r.sp.trans a.sp,r.job.trans a.job,r.df.trans a.df,a.stable.trans r.stable,?_⟩
    intro p hp
    apply Eq.trans (r.rest p ?_) (a.rest p hp)
    rw [a.sp]; unfold Outside at hp; omega

/-- Compare the classified register directly to the decision on the original
frame. The only persistent change outside the stack is the timer debit. -/
theorem classified (h : Incoming x i) (r : Returns x i y) :
    (classify y).r 2 = (if decision x i then token i else 0) ∧
    budget (classify y) i = (if vector x = 32 then dec (budget x i) else budget x i) := by
  have a := returned h r
  have field (d : Nat) : y.m.mem (y.r RSP + (120+d)) = x.m.mem (x.r RSP+d) := by
    rw [a.sp,← Nat.add_assoc,a.rest _ (.inr (by omega)),h.sp]
  have v := field 0
  have q := a.rest (token i+40) (.inl (by cases i <;> decide))
  have cont : continuation y.m.mem (y.r RSP) =
      valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)) := by
    unfold continuation
    rw [show y.m.mem (y.r RSP+168) = _ from field 48,
      show y.m.mem (y.r RSP+160) = _ from field 40,
      show y.m.mem (y.r RSP+136) = _ from field 16]
  change y.m.mem (y.r RSP+120) = x.m.mem (x.r RSP) at v
  unfold classify charge budget vector decision
  dsimp only
  rw [v,a.job,q,cont]
  by_cases t : x.m.mem (x.r RSP) = 32
  · rw [ite_eq_left t,ite_eq_left t]; exact ⟨rfl,ite_eq_left (Eq.refl (token i + 40))⟩
  · rw [ite_eq_right t,ite_eq_right t]; exact ⟨rfl,q⟩

/-- Positive, representable budget is essential: DECQ wraps on zero. -/
theorem tick (h : Incoming x i) (v : vector x = 32) (pos : 0 < budget x i)
    (fits : budget x i < W64) :
    budget (classify (caller x)) i = budget x i - 1 ∧
    ((classify (caller x)).r 2 = 0 ↔ budget x i = 1 ∨
      valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)) = false) := by
  have r : Returns x i (caller x) := .tick ((routing h).mpr v)
  obtain ⟨rdx,q⟩ := classified h r
  change x.m.mem (x.r RSP) = 32 at v
  have ne : token i ≠ 0 := by cases i <;> decide
  rw [rdx,decision,v,← show budget x i = x.m.mem (token i+40) from rfl,(timer pos fits _).2]
  refine ⟨by rw [q,vector,v,ite_eq_left (Eq.refl 32),(timer pos fits true).1],?_⟩
  by_cases one : budget x i = 1
  · simp [one]
  · simp [one,ne,show 1 < budget x i by omega]

theorem tick_returns (h : Incoming x i) (v : vector x = 32) (pos : 0 < budget x i)
    (fits : budget x i < W64) (halt : budget x i = 1 ∨
      valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)) = false) :
    Returns x i (caller x) ∧ decision x i = false := by
  have r : Returns x i (caller x) := .tick ((routing h).mpr v)
  have stop := (tick h v pos fits).2.mpr halt
  rw [(classified h r).1] at stop
  exact ⟨r,by simpa [show token i ≠ 0 by cases i <;> decide] using stop⟩

/-- Ordinary normalized exceptions retire and emit the invalid row. This is
not a rule for NMI, double fault or machine check, whose stubs jump to failed. -/
theorem fault (h : Incoming x i) (cert : Receipt.accept b) (m : BootTraceSample.Metadata x i b)
    (low : vector x < 32) :
    route (caller x) = .synchronous ∧ decision x i = false ∧
    let f := BootTraceSample.sample x outer.ra
    Receipt.route f Receipt.branches = .aborted ∧
    (Receipt.program b).map (·.run f) = some (Receipt.line (BootReportHistory.address i).toNat 0 0,.ret) := by
  have ne : route (caller x) ≠ .timer := fun eq => (Nat.ne_of_lt low) ((routing h).mp eq)
  refine ⟨by cases e : route (caller x) <;> simp_all,?_,?_⟩
  · unfold vector at low
    simp [decision,keep,show x.m.mem (x.r RSP) ≠ 128 by omega, Nat.ne_of_lt low]
  · have small : vector x < 2^64 := by omega
    have lt : (BitVec.ofNat 64 (vector x)).toNat < 32 := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]; exact low
    have diff (n : Receipt.Word) (hn : 32 ≤ n.toNat) : BitVec.ofNat 64 (vector x) ≠ n := by
      intro eq; rw [eq] at lt; omega
    have a := diff 32 (by decide)
    have c := diff 128 (by decide)
    have d := diff 129 (by decide)
    unfold vector at a c d
    dsimp only
    rw [Receipt.checked_interrupt cert,BootTraceSample.agreement h cert m]
    simp only [Receipt.route,Receipt.branches,Receipt.Test.taken,Receipt.spec,
      beq_eq_false_iff_ne.mpr c,bne_iff_ne.mpr d,ite_false,Bool.false_eq_true,
      ite_true,ite_eq_right (not_or.mpr ⟨a,c⟩),ite_eq_left d,and_self]

theorem fault_returns (h : Incoming x i) (cert : Receipt.accept b)
    (m : BootTraceSample.Metadata x i b) (low : vector x < 32)
    (effect : Effect i (caller x) y) : Returns x i y ∧ decision x i = false := by
  obtain ⟨sync,off,aborted,_⟩ := fault h cert m low
  exact ⟨.sync sync (by rw [aborted]; intro e; cases e) effect,off⟩

/-- The very route used by `ServiceGuards.guards`, not just an unsuccessful
host parse. A malformed exit halts before classification or end_service. -/
theorem malformed (h : Incoming x i) (cert : Receipt.accept b) (v : vector x = 129)
    (bad : BootFaultPolicy.malformed (BootTraceSample.sample x outer.ra)) :
    let f := BootTraceSample.sample x outer.ra
    Receipt.route f Receipt.branches = .failed ∧
    (Receipt.program b).map (·.run f) = some (Receipt.banner false,.halt 17) ∧
    ∀ z, ¬Returns x i z := by
  generalize eq : BootTraceSample.sample x outer.ra = f at bad ⊢
  have run := BootFaultPolicy.step f
  have loud : ¬BootFaultPolicy.silent f := by rw [BootFaultPolicy.silent,bad.1]; decide
  rw [ite_eq_right loud,ite_eq_left bad] at run
  have fail : Receipt.route f Receipt.branches = .failed := by
    have stop := congrArg Prod.snd run
    have ne : f.vector ≠ 32 := by rw [bad.1]; decide
    simp only [Receipt.Program.run,Receipt.expected,ite_eq_right ne] at stop
    cases e : Receipt.route f Receipt.branches <;> rw [e] at stop <;> first | rfl | contradiction
  refine ⟨fail,by rw [Receipt.decoded cert,Option.map_some,run],?_⟩
  intro z r
  cases r with
  | tick t => have := (routing h).mp t; omega
  | sync _ ok _ => exact ok (eq ▸ fail)

/-- Reference IRQ memory for the reset footprint: it includes the actual
post-classification budget, even on the last tick. -/
def charged (x y : XSt) (i : Bool) := x.setM (token i+40) (budget (classify y) i)

private theorem incoming (h : Incoming x i) : Incoming (charged x y i) i := by
  refine ⟨⟨h.stackPage,h.jobs,h.resultPage⟩,h.sp,?_,?_,?_,?_⟩
  · have ne : x.r RSP + 24 ≠ token i + 40 := by rw [h.sp]; cases i <;> decide
    exact (ite_eq_right ne).trans h.cs
  · have ne : current ≠ token i + 40 := by cases i <;> decide
    exact (ite_eq_right ne).trans h.active
  · exact (ite_eq_right (show token i+8 ≠ token i+40 by omega)).trans h.cr3
  · exact (ite_eq_right (show token i+16 ≠ token i+40 by omega)).trans h.peer

private theorem charged_frame (h : Incoming x i) (r : Returns x i y) :
    AtService i (charged x y i) (classify y) := by
  have a := returned h r
  unfold charged budget classify charge
  dsimp only
  rw [a.job]
  split
  · refine ⟨a.sp,a.job,a.df,⟨a.stable.tlb,a.stable.cr3,a.stable.cpl,a.stable.smap,
      a.stable.ac,a.stable.pkru⟩,?_⟩
    intro p hp
    simp only [XSt.set,XSt.setM,X86.upd,ite_true,a.rest p hp]
  · refine ⟨a.sp,a.job,a.df,⟨a.stable.tlb,a.stable.cr3,a.stable.cpl,a.stable.smap,
      a.stable.ac,a.stable.pkru⟩,?_⟩
    intro p hp
    simp only [XSt.set,XSt.setM,X86.upd]
    split
    · next eq => rw [eq]
    · exact a.rest p hp

def resetEntry (y : XSt) := BootExitToReset.setup (classify y)

/-- Both timer and returning fault paths reuse the service and reset CALLs,
including their stack translations and physical return addresses. -/
theorem reaches_reset (h : Incoming x i) (r : Returns x i y) (stop : (classify y).r 2 = 0)
    (cert : Receipt.accept b) (m : BootTraceSample.Metadata x i b) (hits : DataHits x i) :
    decision x i = false ∧ Ready i (charged x y i) (resetEntry y) ∧
    Scrub.Low.Call (job i) (resetEntry y) ∧ (resetEntry y).m.mem (token i+24) = 8*data i := by
  rw [(classified h r).1] at stop
  have no : decision x i = false := by
    cases d : decision x i
    · rfl
    · rw [d,ite_eq_left (Eq.refl true)] at stop
      exact False.elim ((show token i ≠ 0 by cases i <;> decide) stop)
  have inc := incoming (y := y) h
  have ready := (footprint inc (charged_frame h r)).2.2.2.2.2
  have loaded : BootTraceSample.Metadata (charged x y i) i b := by
    simp only [BootTraceSample.Metadata,charged,XSt.setM,X86.upd,
      ite_eq_right (show token i+24 ≠ token i+40 by omega),
      ite_eq_right (show token i+32 ≠ token i+40 by omega)]
    exact m
  refine ⟨no,ready,ready.call inc cert loaded hits,?_⟩
  exact (BootTraceSample.metadata_eq cert (ready.metadata i loaded)).1.trans (by cases i <;> rfl)

def words (x : XSt) (j : Nat) := x.m.mem (8*j)

private theorem accounts {z : XSt} (a : Ready i (charged x y i) z) :
    (∀ j, Same j (words x) (words z)) ∧ Quota.Low.View z (words x) := by
  have hi : frame i + 120 ≤ 8*base ∧ token i+40 < 8*base := by cases i <;> decide
  have above (k : Nat) (hk : base ≤ k) : words z k = words x k := by
    unfold words
    rw [a.rest _ (.inr (by omega))]
    exact ite_eq_right (show 8*k ≠ token i+40 by omega)
  constructor
  · intro j
    constructor
    · unfold words
      rw [a.rest _ (.inl (by cases i <;> cases j <;> decide))]
      exact ite_eq_right (show 8*saved j ≠ token i+40 by cases i <;> cases j <;> decide)
    · intro k _
      have lo : base ≤ addr j := by cases j <;> decide
      exact above _ (by omega)
  · intro k hk
    apply above
    rcases hk with rfl | hk
    · omega
    · have : base ≤ 0xc0040 := by decide
      omega

/-- Retire any non-resumable returning event, with live quota and word
bounds required only at IRQ entry. Both jobs' rows survive classification,
including the timer store; the reset and quota calls cannot revive the job. -/
theorem retire (h : Incoming x i) (r : Returns x i y) (off : decision x i = false)
    (gate : PairedImage.accept b) (cert : Receipt.accept b) (m : BootTraceSample.Metadata x i b)
    (hits : DataHits x i) {fuel} (live : Held (words x) i fuel false)
    (fits : Quota.Low.Fits (words x)) (scratch : Nat → Nat) :
    (classify y).r 2 = 0 ∧ ∃ s w n f z,
      XSteps Scrub.reset 0 (resetEntry y) 28 s 11283 ∧
      Reset scratch (words (resetEntry y)) (data i) 1024 w ∧
      Quota.Low.Effect b i .finish (Quota.Low.seed (select w i) i) f n 1 ∧
      Quota.Low.Effect b i .reserve (Quota.Low.reenter i f) z n 0 ∧
      ServiceLifecycle.endService s.m.mem (s.r 3) f z = some i ∧ Held n i fuel true ∧
      Same (!i) (words x) n ∧ BootQuotaChain.NoReplay n i := by
  have stop : (classify y).r 2 = 0 := by rw [(classified h r).1,off]; rfl
  obtain ⟨_,ready,call,ptr⟩ := reaches_reset h r stop cert m hits
  obtain ⟨same,view⟩ := accounts ready
  have fits' : Quota.Low.Fits (words (resetEntry y)) := by
    intro k hk; rw [words,view k hk]; exact fits k hk
  obtain ⟨s,w,n,f,z,path,reset,finish,replay,ok,done,peer,no⟩ :=
    ServiceLifecycle.run gate scratch call ready.df ready.job ptr (live.move (same i)) fits'
  exact ⟨stop,s,w,n,f,z,path,reset,finish,replay,ok,done,
    ⟨peer.1.trans (same _).1,fun k hk => (peer.2 k hk).trans ((same _).2 k hk)⟩,no⟩

/-- No incoming-frame premise here: a kernel CS, wrong stack or wrong CR3
prevents dispatch even with arbitrary returning hooks. -/
theorem rejected (trace service : Hook)
    (bad : x.m.mem (x.r RSP+24) ≠ 0x23 ∨
      (save x).r RSP ≠ (save x).m.mem current + 0x3f50 ∨
      (save x).m.cr3 ≠ (save x).m.mem ((save x).m.mem current + 8)) :
    handler trace service x = none := by
  cases e : handler trace service x with
  | none => rfl
  | some u =>
    obtain ⟨cs,sp,cr⟩ := BootInterrupt.guards e
    exact False.elim (bad.elim (· cs) fun d => d.elim (· sp) (· cr))

/-- After classification, even arbitrary partial reset/quota observations
cannot pass a failed scan, unknown TCB or a mismatching quota observation. -/
theorem failed (s f z : XSt) : ServiceLifecycle.endService s.m.mem (s.r 3) f z = none ↔
    ServiceLifecycle.route s.m.mem (s.r 3) = none ∨
    ∃ j, ServiceLifecycle.route s.m.mem (s.r 3) = some j ∧
      (f.r 0 ≠ 1 ∨ f.m.mem (8*(addr j+1)) ≠ 0 ∨ f.m.mem (8*(addr j+2)) ≠ 1 ∨
       f.m.mem (8*(addr j+3)) ≠ 0 ∨ z.r 0 ≠ 0) := by
  simp only [ServiceLifecycle.failed,ServiceLifecycle.guards_fail]

end FormLang.Architecture.ServiceInterrupts
