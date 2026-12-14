import FormLang.Architecture.ServiceReuse
import FormLang.Architecture.ServiceLoaded

/-! Warm paired invocations after a loaded SERVICE outcome. Ingress supplies
checked images, refreshes four immutable record words per lane and publishes
both requests before execution. Owner and epoch may change arbitrarily:
this is a RAM sanitation result, not authentication or a supervisor restart. -/
namespace FormLang.Architecture.ServiceReuseChain
open Backend.X64 BootPair BootSerialReturn ServiceRun ServiceCertificate ServiceHandoff
open ServiceReuse
open BootCacheWalk (byteImageMem)
open Sys.KBootPages (privateByte)

structure Batch where
  image : Image
  wire : Receipt.Bytes
  ok : ServiceCapstone.check image = some wire
  exit : Guest.Exit.check image
  request : Bool → Sys.KService.Request
  input : ∀ i, PairedService.Input image (jobId i) (request i)
  padding : ∀ i j, (request i).code.length ≤ j → j < 256 →
    ServiceCertificate.word image (jobId i) (3+j) = 0
  gf : Nat → Nat
  budget : Nat
  lsr : Nat → Nat
  polls : Within budget lsr

abbrev Field (i : Bool) (a : Nat) := token i < a ∧ a ≤ token i + 32 ∧ a % 8 = 0

def refill (x : XSt) (r : Batch) (a : Nat) :=
  if Field false a ∨ Field true a then byteImageMem r.image a
  else (reuse (reuse x false (r.request false)) true (r.request true)).m.mem a

/-- No other scratch, inactive RAM or record words are replaced at ingress.
This is not a frame for the intervening guest and supervisor execution. -/
theorem frame (x : XSt) (r : Batch) (a : Nat)
    (away : ∀ i, ¬ Field i a ∧ ¬ Written i (r.request i) a ∧ a ≠ 8*slot i) :
    refill x r a = x.m.mem a := by
  rw [refill,ite_eq_right (show ¬ (Field false a ∨ Field true a) from
    fun h => h.elim (away false).1 (away true).1),
    ServiceReuse.frame _ _ (away true).2.1 (away true).2.2,
    ServiceReuse.frame _ _ (away false).2.1 (away false).2.2]

private theorem apart {i a} (ha : privateByte (jobId i) a) (j : Bool) :
    ¬ Field j a ∧ a ≠ 8*slot j ∧ (privateByte (jobId j) a → i = j) := by
  cases i <;> cases j <;>
    simp [Field,privateByte,jobId,Sys.KBootQuota.job,Sys.KBootPages.root,slot,token] at ha ⊢ <;> omega

private theorem single (x : XSt) (r : Batch) (i : Bool) (a : Nat)
    (ha : privateByte (jobId i) a) :
    refill x r a = (reuse x i (r.request i)).m.mem a := by
  rw [refill,ite_eq_right (show ¬ (Field false a ∨ Field true a) from
    fun h => h.elim (apart ha false).1 (apart ha true).1)]
  have other (j : Bool) (ne : i ≠ j) : ¬ Written j (r.request j) a :=
    fun h => ne ((apart ha j).2.2 (within_data (r.input j).len h).1)
  cases i with
  | false => exact ServiceReuse.frame _ _ (other true (by decide)) (apart ha true).2.1
  | true =>
    have eq := ServiceReuse.frame x _ (other false (by decide)) (apart ha false).2.1
    simp only [reuse,publish,X86.upd,stage] at eq ⊢
    rw [eq]

theorem published (x : XSt) (r : Batch) (i : Bool) : refill x r (8*slot i) = token i := by
  have away : ¬ (Field false (8*slot i) ∨ Field true (8*slot i)) := by cases i <;> decide
  rw [refill,ite_eq_right away]
  cases i with
  | true => rfl
  | false =>
    have outside : ¬ Written true (r.request true) (8*slot false) := fun h =>
      (apart (within_data (r.input true).len h).1 false).2.1 rfl
    rw [ServiceReuse.frame _ _ outside (by decide)]
    rfl

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- All 1024 words per lane, including slack and the entire stack. -/
theorem private_words (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (r : Batch) (i : Bool) (j : Nat) (hj : j < 1024) :
    refill p.d.out r (base i + 8*j) = fresh (r.request i) j := by
  rw [single _ _ i _ (by unfold privateByte base Placement.dataPA; omega)]
  exact layout ok exit p (r.input i).len i _ hj

theorem ready (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (r : Batch) : ServiceEntry.Ready r.image (refill p.d.out r) := by
  refine ⟨?_,?_,published _ _ true⟩
  · intro i j hj
    rw [single _ _ i _ (by unfold privateByte Placement.dataPA; omega)]
    have start := ServiceReuse.start ok exit p (r.input i) (r.padding i)
    exact (start.ready.data j hj).trans ((BootExitContext.start r.image i).ready.data j hj).symm
  · intro i d hd
    have field : Field false (token i+d) ∨ Field true (token i+d) := by
      cases i <;> simp [Field,token] at hd ⊢ <;> omega
    rw [refill,ite_eq_left field]

open BootInterrupt ServiceExitGate in
private theorem irq_frame (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    (a : Nat) (high : base true ≤ a) : p.a.irq.m.mem a = p.a.guest.x.m.mem a := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  let e := p.a.guest
  let s := supervisor e.kernel (Guest.Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b false) e.user
  have hit := BootIDT.delivers cert .exit s false u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert false) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  have sep : current < base true ∧ BootInterrupt.frame false + 168 < base true ∧
      token false ≤ base true := by decide
  refine Eq.trans (b := s.m.mem a) ?_
    (BootSecondEntry.above_stack valid shim e.start e.shim e.path a (by omega))
  have away (k : Nat) (hk : k ≤ 48) : a ≠ BootInterrupt.frame false + 120 + k := by omega
  rw [eq]
  simp only [install,ite_eq_right (show a ≠ current by omega),
    ite_eq_right (show a ≠ BootInterrupt.frame false + 120 by omega),
    ite_eq_right (away 8 (by decide)),ite_eq_right (away 16 (by decide)),
    ite_eq_right (away 24 (by decide)),ite_eq_right (away 32 (by decide)),
    ite_eq_right (away 40 (by decide)),ite_eq_right (away 48 (by decide))]

/-- At B's actual entry, A's arena has been scrubbed, and B's entire
arena (not just its first 259 words) has survived A and the dispatch. -/
theorem second (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    (j : Nat) (hj : j < 1024) :
    p.d.guest.x.m.mem (base false + 8*j) = 0 ∧
    p.d.guest.x.m.mem (base true + 8*j) = p.a.guest.x.m.mem (base true + 8*j) := by
  have priv (i : Bool) : privateByte (jobId i) (base i + 8*j) := by
    unfold privateByte base Placement.dataPA; omega
  have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
  rw [eq,Lane.out,p.a.branch.payload _ _ (priv false),p.a.branch.payload _ _ (priv true)]
  constructor
  · rw [show base false + 8*j = 8*(Scrub.Low.first (BootTSS.tenant false)+j) by
      change 0x107000 + 8*j = 8*(0x20e00+j); omega]
    exact p.a.effect.clear j hj
  · have keep := p.a.effect.frame (base true + 8*j)
      (.inr (by change 0x10cf38 ≤ 0x111000 + 8*j; omega))
      (by intro k hk; change 0x111000 + 8*j ≠ 8*(0x20e00+k); omega)
    exact keep.trans ((p.a.ready.payload _ _ (priv true)).1.trans
      (irq_frame ok p _ (Nat.le_add_right _ _)))

/-- Each link starts with the whole RAM map obtained by refilling the
previous terminal state. The initial registers and translation view are
supplied by the next image. The projection does not splice boot traces. -/
def Chain (x : XSt) : List Batch → XSt → Prop
  | [], z => z = x
  | r :: rs, z => ∃ p : Pair r.image r.budget r.lsr,
      p.a.guest.x = firstUser r.image (refill x r) ∧
      (∀ i j, j < 1024 → p.a.guest.x.m.mem (base i + 8*j) = fresh (r.request i) j) ∧
      (∀ j, j < 1024 → p.d.guest.x.m.mem (base false + 8*j) = 0 ∧
        p.d.guest.x.m.mem (base true + 8*j) = fresh (r.request true) j) ∧
      p.a.guest.gf = r.gf ∧ p.d.guest.gf = r.gf ∧ Outcome p r.wire ∧
      Chain p.d.out rs z

/-- The terminal invariant is reusable even for empty chains. -/
def Retired (x : XSt) : Prop :=
  (∀ i, x.m.mem (8*slot i) = 0) ∧
  ∀ t a, privateByte t a → x.m.mem (cell a) = 0

theorem extend (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (post : Outcome p uart) (rs : List Batch) :
    ∃ z, Chain p.d.out rs z ∧ Retired z := by
  induction rs generalizing b uart B lsr with
  | nil => exact ⟨p.d.out,rfl,post.dead,cleared_word ok exit p⟩
  | cons r rs ih =>
    obtain ⟨next,init,a,d,_⟩ := inheritRAM (ready ok exit p r) r.ok r.exit r.gf r.polls
    have done := outcome r.ok r.exit next
    obtain ⟨z,tail,clean⟩ := ih r.ok r.exit next done
    have first : ∀ i j, j < 1024 → next.a.guest.x.m.mem (base i + 8*j) = fresh (r.request i) j := by
      rw [init]; exact private_words ok exit p r
    refine ⟨z,⟨next,init,first,?_,a,d,done,tail⟩,clean⟩
    intro j hj
    obtain ⟨zero,keep⟩ := second r.ok next j hj
    exact ⟨zero,keep.trans (first true j hj)⟩

/-- One loaded execution with voluntary yields followed by arbitrarily many
warm pairs. No same-owner or same-image premise on successive batches. -/
theorem loaded (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (frames : ∀ i, ServiceStart.frameCheck b i) (scratch : Sys.X86Trap.St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (w : Within B lsr) (rs : List Batch) :
    ∃ p : Pair b B lsr, ServiceLoaded.Result p uart scratch gf retire ∧
      ∃ z, Chain p.d.out rs z ∧ Retired z := by
  obtain ⟨p,h⟩ := ServiceLoaded.execute ok exit frames scratch gf retire w
  exact ⟨p,h,extend ok exit p h.post rs⟩

end FormLang.Architecture.ServiceReuseChain
