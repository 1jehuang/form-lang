import FormLang.Stage2.ProofLinked
import FormLang.Stage2.ProofCheckedJobs

/-! The compiler may fail before a single proof call. Otherwise it
supplies all three measured spans, in particular the ELF payload after
skipping the first 5120 words. We reconstruct the proof caller on dirty
RAM *before* choosing any parser or checker replies. This is the audited
artifact path: the independent parser correspondence check is additional
to the guest driver's own status. Nothing here identifies those two tests. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofInbox ProofSource NativeTrapRun NativeBootstrap
open LinuxExec (State Window)
open HostFile (Request)
open ProofDriver (RAM Ports)

universe u
variable {seed bs : Bytes} {e : Metadata.Inputs} {world : ProofInbox.Directory}
  {files : Files} {cs : List Nat} {hw : World} {counter : Nat} {w : Window} {x y : State}
  {cells : Nat → Nat} {r : Request} {p : Plan} {dirty h : RAM} {io : Ports} {s : TermQuote.Snapshot}

theorem Prepared.authorize_iff (a : Prepared p s dirty h) (verified : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : ProofDriver.Returned seed h io) :
    ProofDriver.authorize h io p = true ↔
      ProofDriver.verdict h io = 1 ∧ Passed true p s (evidence p h io) := by
  rw [ProofDriver.authorize_iff verified a.big src a.input calls,a.same,replay_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,origin,pass⟩
    cases src.unique origin; exact pass
  · exact fun pass => ⟨_,src,pass⟩

/-- The accepted driver walk and policy are actual computations. The
caller-side check never accepts a failed driver, even if a prefix could
be arbitrarily completed to an independently valid proof. -/
def approved (p : Plan) (h : RAM) (io : Ports) (r : Request) (bs : Bytes) : Bool :=
  ProofDriver.authorize h io p && r.check bs && HostFile.referenceOK r.ref bs

theorem approved_iff : approved p h io r bs = true ↔
    ProofDriver.authorize h io p = true ∧ r.check bs = true ∧ HostFile.referenceOK r.ref bs = true := by
  simp only [approved,Bool.and_eq_true,and_assoc]

theorem approved_jobs (a : Prepared p s dirty h) (verified : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : ProofDriver.Returned seed h io)
    (pass : approved p h io r bs = true) :
    Claims.{u} true files p s (evidence p h io) ∧ CheckedHeap.{u} p s h io ∧
    (ProofDriver.run h io).seen = p.emit.jobs ∧ ∀ j ∈ p.emit.jobs, ProofDriver.Called h io j :=
  a.sound verified src calls (approved_iff.mp pass).1

private theorem limits {m : RAM} {n : Nat} (cap : n ≤ Resource.maxText)
    (cand : HostFile.candidate m n = some bs) (p : Plan) :
    (view p m).image.length ≤ 524288 ∧ (view p m).payload.length ≤ 241664 := by
  obtain ⟨form,elf,_,_⟩ := HostFile.candidate_exact.mp cand
  change SelfHost.OUT ≤ m LENW ∧ m LENW ≤ SelfHost.OUT + 4*n ∧ _ at form
  change 5248000 < m 5242879 ∧ m 5242879 ≤ 5489664 at elf
  change n ≤ 131072 at cap
  simp only [view,isaSnapshot,NativePublication.words,List.length_map,List.length_range,
    List.length_drop]
  have count : NativePublication.count m = m 5242879 - 5242880 := rfl
  omega

structure Launched (files : Files) (cs : List Nat) (m : RAM) (dirty : RAM)
    (p : Plan) (bs : Bytes) (h : RAM) : Prop where
  source : From true files p
  selected : Selected p cs
  candidate : HostFile.candidate m cs.length = some bs
  setup : Prepared p (view p m) dirty h

namespace Linked
variable (link : Linked seed e world files cs hw counter w x y cells)
include link

theorem launch_jobs (dirty : RAM) :
    (¬Compiles cs ∧ (LinuxExec.view w y).mem (NativeElf.base-1) = 0 ∧
      NativeFileProtocol.extract cells cs.length = none ∧
      ∀ t r, measured files (LinuxExec.view w y).mem cs.length t r = none) ∨
    ∃ p bs h, Launched files cs (LinuxExec.view w y).mem dirty p bs h := by
  have run := link.linux.machine.decision
  obtain ⟨p,src,sel⟩ := link.input.selection
  cases cand : HostFile.candidate (LinuxExec.view w y).mem cs.length with
  | none =>
    have no : ¬Compiles cs := by
      intro good
      obtain ⟨_,_,build⟩ := good.build
      cases cand.symm.trans (run.candidate build)
    refine .inl ⟨no,run.refused no,link.agree.symm.trans cand,?_⟩
    intro t r
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro b hit
    cases cand.symm.trans ((measured_at src).mp hit).2.1
  | some file =>
    obtain ⟨image,payload⟩ := limits link.linux.machine.loaded.2.1 cand p
    obtain ⟨h,setup⟩ := src.prepare (s := view p (LinuxExec.view w y).mem) rfl image payload dirty
    exact .inr ⟨p,file,h,src,sel,cand,setup⟩

/-- The exact pre-open criterion for the observed transcript. The
left-hand side does not compute a new ELF or rerun the proof checkers.
The right-hand side does not mention the compiler implementation. -/
theorem checked_iff (a : Launched files cs (LinuxExec.view w y).mem dirty p bs h)
    (calls : ProofDriver.Returned seed h io) :
    approved p h io r bs = true ↔ ProofDriver.verdict h io = 1 ∧
      Allowed seed world e.path (evidence p h io) r bs := by
  rw [approved_iff,a.setup.authorize_iff link.input.verified a.source calls,
    ← (link.gate (evidence p h io) r).2 bs,measured_at a.source]
  simp only [a.candidate,true_and,and_assoc]

/-- In particular, a complete successful walk with mismatched parser
outputs cannot authorize the public file, regardless of the policy. -/
theorem checked_gate (a : Launched files cs (LinuxExec.view w y).mem dirty p bs h)
    (calls : ProofDriver.Returned seed h io) :
    approved p h io r bs = true ↔ ProofDriver.verdict h io = 1 ∧
      measured files cells cs.length (evidence p h io) r = some bs := by
  rw [link.checked_iff a calls,link.input.measured link.compiled]

end Linked
end FormLang.Stage2.ProofGate
