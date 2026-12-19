import FormLang.Stage2.HostedCompilePacket
import FormLang.Stage2.HostedCompileCandidate
import FormLang.Stage2.HostedCompileGate
import FormLang.Stage2.HostedCompileInvariant
import FormLang.Stage2.HostedCompileNestedProofFresh
import FormLang.Stage2.ProofBudgetNative
import FormLang.Stage2.ProofBudgetStability

/-!
# The candidate copied by slot 23 is the one checked by slot 21

Use the command event itself as the pre-state of the proof service. There
is no intervening installation, reconstructed transcript, or supplied flag.
Resume the caller with the measured post-RET arena. Retain the exact
arithmetic and instruction audit used to construct this driver. The
shared-stack dispatch is proved separately in HostedCompileNestedProof.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofGate (Files From Prepared)
open ProofSource (Plan)
open ProofDriver (RAM wire read write)
open TermQuote (Snapshot)

variable {p : Plan} {m h : RAM} {s t u : St} {files : Files}

open Artifact (Bytes)
open HostPort (Fits)
open ProofDriver.Budget (ports audit)
open ProofGate
open SimdGuest.Host.Witness (window)
open LinuxExec (State)

universe u
variable {seed : Bytes} {fuel : Nat} {e : Event} {x y : State} {tr : ProofDriver.Trace}

/-- Physical proof driver at one compiler call. Record its initial homes
so that the same source dialogue can run at a nested host entry. Guest
invocations use the driver's mapping and its return supplies the reply. -/
structure Driver (seed : Bytes) (fuel : Nat) (e : Event) : Prop where
  command : e.command = 21
  measured : audit seed fuel e.before = true
  execution : ∃ x s es tr y, HostPort.Entry window x ∧ HostPort.Mapped window x.mem e.before ∧
    Port.regs window x = (fun _ => 0) ∧ Port.Direct seed window fuel x e.before s es tr y ∧
    e.after = (HostPort.view window y).mem

theorem Driver.preserved (d : Driver seed fuel e) : HostedProof.Preserved e.before e.after := by
  obtain ⟨_,_,_,_,_,_,_,_,a,eq⟩ := d.execution
  rw [eq]
  intro i hi
  exact (a.result.ram i (by unfold HostedProof.Protected LinuxSeed.hostWords at *; omega)).trans
    (a.observed.done.same i hi)

theorem Driver.receipts (d : Driver seed fuel e) (ok : e.after 12005 = 1) :
    HostedProof.Receipts e.before (ports seed fuel) e.after := by
  obtain ⟨_,_,_,_,_,_,_,_,a,eq⟩ := d.execution
  rw [eq] at ok ⊢
  exact a.receipts ok

theorem Driver.verdict (d : Driver seed fuel e) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) {snap} (ready : Prepared p snap e.before e.before) :
    (e.after 12005 = 1 ↔ Walk p e.before (ports seed fuel) ∧
      Claims.{u} true files p snap (evidence p e.before (ports seed fuel)) ∧
      CheckedHeap.{u} p snap e.before (ports seed fuel)) ∧
    (e.after 12005 ≠ 1 ↔ FirstFault p e.before (ports seed fuel)) := by
  obtain ⟨_,state,_,_,last,_,_,_,a,eq⟩ := d.execution
  have flag : e.after 12005 = state.mem 12005 := by rw [eq]; exact a.result.ram _ (by decide)
  have v := a.observed.verdict.{u} ok src ready
  rw [flag,and_iff_right v.accepted,← v.rejected,v.flag]
  rw [ProofDriver.reject_iff,ne_eq,ProofDriver.verdict_iff]

/-- The exact memory that the store at line 487 transmits. -/
def sent (s : St) : RAM := Isa.upd s.mem 9999 21

/-- A packet made by the candidate loops, the proof call on that packet
and the exact slot 23 return, with no frame hypothesis on the reply. -/
structure Judged (seed : Bytes) (fuel : Nat) (p : Plan) (s t : St) (e : Event) : Prop where
  pre : Candidate.Input s
  valid : Candidate.Valid s
  layout : Candidate.Layout s e.before
  prepared : Prepared p (packet p s) e.before e.before
  copied : ∃ u, Run B.final_image s B.before_487 u [] ∧ Candidate.Copied s u ∧ e.before = sent u
  path : Run B.final_image s B.halt t [e]
  driver : Driver seed fuel e
  final : t.mem = Isa.upd e.after 75 (Gate.result e.after)

namespace Judged
variable (j : Judged seed fuel p s t e)
include j

theorem decision (ok : LinuxSeed.verify seed = true) (src : From true files p) :
    (t.mem 75 = 0 ↔ Walk p e.before (ports seed fuel) ∧
      Claims.{u} true files p (packet p s) (evidence p e.before (ports seed fuel)) ∧
      CheckedHeap.{u} p (packet p s) e.before (ports seed fuel)) ∧
    (t.mem 75 ≠ 0 ↔ FirstFault p e.before (ports seed fuel)) := by
  rw [j.final]
  change (Gate.result e.after = 0 ↔ _) ∧ (Gate.result e.after ≠ 0 ↔ _)
  rw [ne_eq,Gate.success]
  exact j.driver.verdict ok src j.prepared

/-- The cold compiler's final status store preserves the proof driver's
receipts. It does not itself implement the live compiler's admission policy. -/
theorem receipts (ok : t.mem 75 = 0) :
    HostedProof.Receipts e.before (ports seed fuel) t.mem := by
  rw [j.final] at ok ⊢
  change Gate.result e.after = 0 at ok
  apply (j.driver.receipts ((Gate.success _).mp ok)).transfer
  intro i hi
  unfold HostedProof.ResultCell at hi
  exact ite_eq_right (show i ≠ 75 by omega)

theorem keep (i : Nat) (off : i ≠ 75) (safe : HostedProof.Protected i) :
    t.mem i = e.before i := by rw [j.final,Isa.upd,ite_eq_right off,j.driver.preserved i safe]

theorem arguments : Resolve.Arguments s t := by
  intro i cell
  unfold Resolve.DriverWord at cell
  exact (j.keep i (by omega) (by unfold HostedProof.Protected; omega)).trans
    (j.layout.low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem candidate : t.mem 72 = 3700000 ∧ t.mem 73 = 4 * (Candidate.elf s).length ∧ t.mem 74 = 4 ∧
    At t.mem 3700000 (Candidate.elf s) ∧ At t.mem 3705120 (Candidate.payload s) ∧
    At t.mem 2100000 (Candidate.image s) := by
  have keep := j.keep
  have count := j.valid.size
  have rows := j.pre.bound
  rw [keep 72 (by decide) (by unfold HostedProof.Protected; omega),
    keep 73 (by decide) (by unfold HostedProof.Protected; omega),
    keep 74 (by decide) (by unfold HostedProof.Protected; omega)]
  refine ⟨j.layout.base,j.layout.bytes,j.layout.width,At_frame j.layout.candidate ?_,
    At_frame (j.layout.body j.valid) ?_,At_frame j.layout.isa ?_⟩
  all_goals
    intro i lo hi
    simp only [Candidate.elf,Candidate.image,Candidate.payload,ProofDriver.read_length] at hi
    exact keep i (by omega) (by unfold HostedProof.Protected; omega)

end Judged

theorem judge_at (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (pre : Candidate.Input s) (pending : Pending p s.mem) (fit : Fits s)
    (path : Run B.final_image s B.before_487 t []) (copy : Candidate.Copied s t)
    (tests : audit seed fuel (sent t) = true) : ∃ z, ∃ e : Event, e.before = sent t ∧ Judged seed fuel p s z e := by
  have packetReady : Prepared p (packet p s) (sent t) (sent t) :=
    copy.request.prepared copy.valid pre.bound src pending
  have fits := path.fits fit (fun _ mem => nomatch mem)
  have room : HostPort.Bounded (sent t) := fits.mem.upd 9999 (by decide : 21 < 2^64)
  obtain ⟨x,frame,cleared⟩ := Port.representable_fresh room
  have fresh : Port.regs window x = fun _ => 0 := funext fun i => cleared i.val (by omega)
  obtain ⟨state,es,tr,y,run⟩ := Port.execute_direct ok src packetReady tests frame.stack
    (HostPort.Witness.deep (Nat.le_refl _)) frame.entry frame.mapped
  let ev : Event := ⟨21,sent t,(HostPort.view window y).mem⟩
  have driver : Driver seed fuel ev := ⟨rfl,tests,x,state,es,tr,y,frame.entry,frame.mapped,fresh,run,rfl⟩
  obtain ⟨z,finish,final,_⟩ := Gate.run t ev.after
  exact ⟨z,ev,rfl,pre,copy.valid,copy.request,packetReady,⟨t,path,copy,rfl⟩,path.silentThen finish,driver,final⟩

theorem judge (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (pre : Candidate.Input s) (pending : Pending p s.mem) (fit : Fits s)
    (path : Run B.final_image s B.before_487 t []) (copy : Candidate.Copied s t)
    (tests : audit seed fuel (sent t) = true) : ∃ z e, Judged seed fuel p s z e := by
  obtain ⟨_,_,_,done⟩ := judge_at ok src pre pending fit path copy tests
  exact ⟨_,_,done⟩

/-- A failed candidate guard never sends a proof command. A missing
certificate of bounded execution is *not* a claim about the proof flag. -/
theorem decide_candidate (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (pre : Candidate.Input s) (pending : Pending p s.mem) (fit : Fits s) (fuel : Nat) :
    (∃ t, Run B.final_image s B.halt t [] ∧ Candidate.Rejected s t) ∨
    (∃ t, Run B.final_image s B.before_487 t [] ∧ Candidate.Copied s t ∧
      ProofDriver.Budget.Incomplete seed fuel (sent t)) ∨
    ∃ z e, Judged seed fuel p s z e := by
  rcases Candidate.run pre with ⟨t,path,copy⟩|bad
  · right
    cases tests : audit seed fuel (sent t) with
    | false => exact .inl ⟨_,path,copy,(ProofDriver.Budget.incomplete_iff ok).mpr tests⟩
    | true => exact .inr (judge ok src pre pending fit path copy tests)
  exact .inl bad

end FormLang.Stage2.HostedCompile
