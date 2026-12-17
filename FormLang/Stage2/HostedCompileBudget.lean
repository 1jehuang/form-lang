import FormLang.Stage2.HostedCompileOutcome
import FormLang.Stage2.ProofBudgetRetarget
import FormLang.Stage2.HostPortTraceMap

/-!
# Changing the measurement budget without replacing the compiler return

The budget controls only the replay of proof guests. Slot 21, if present,
is the very last compiler event. All earlier commands use the same physical
states at any budget. The returning case preserves even an unsuccessful
proof response, including its seven status words.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Deep)
open ProofDriver.Budget (ports audit peak audit_exact)
open ProofGate (Files)
open ProofSource (Plan)
open ProofInbox (Root Directory)
open ProofInbox.Metadata (Inputs)

variable {seed file : Bytes} {w : Window} {d : Deep w 256} {x y : State}
  {ip exit fuel other : Nat} {e : Inputs} {world : Directory} {ev : Event} {es : List Event}
  {files : Files} {p : Plan} {s z : St} {r : Root} {snap : TermQuote.Snapshot}

/-- The command guard is needed: file commands have no proof audit. -/
def Enough (seed : Bytes) (other : Nat) (es : List Event) : Prop :=
  ∀ ev ∈ es, ev.command = 21 → audit seed other ev.before = true

theorem Local.not_proof (h : Local seed ev) : ev.command ≠ 21 := by
  cases h with
  | reset r => have := r.command; omega
  | guest _ _ => omega

theorem Resolve.Schedule.not_proof {jobs} (calls : Resolve.Schedule seed e world jobs es) :
    ∀ ev ∈ es, ev.command ≠ 21 := by
  induction calls with
  | nil => simp
  | silent h _ ih => exact List.forall_mem_cons.mpr ⟨h.not_proof,ih⟩
  | file h _ ih => exact List.forall_mem_cons.mpr ⟨by rw [h.command]; decide,ih⟩

theorem Built.not_proof (b : Built seed files p s z es snap file) : ∀ ev ∈ es, ev.command ≠ 21 := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := b.chain
  refine List.forall_mem_append.mpr ⟨fun _ hit => (c.calls _ hit).not_proof,?_⟩
  cases tail with
  | scalar => simp
  | vector call => simp [call.command]

theorem Judged.retarget (j : Judged seed fuel p s z ev) (ok : LinuxSeed.verify seed = true)
    (pass : audit seed other ev.before = true) : Judged seed other p s z ev := by
  obtain ⟨_,_,_,_,_,entry,mapped,fresh,old,eq⟩ := j.driver.execution
  obtain ⟨_,next⟩ := old.retarget ok j.prepared.input j.driver.measured pass
  exact ⟨j.pre,j.valid,j.layout,j.prepared,j.copied,j.path,
    ⟨j.driver.command,pass,_,_,_,_,_,entry,mapped,fresh,next,eq⟩,j.final⟩

namespace Transaction
variable (h : Transaction seed fuel e world r files p s z es ev snap file)
include h

theorem prefix_free : ∀ call ∈ es, call.command ≠ 21 := by
  obtain ⟨_,_,_,front,⟨_,built,_⟩,rfl⟩ := h.chain
  exact List.forall_mem_append.mpr ⟨front.calls.not_proof,built.not_proof⟩

theorem measured : audit seed fuel ev.before = true ∧ ProofDriver.Input ev.before p.emit := by
  obtain ⟨_,_,_,_,⟨_,_,j⟩,_⟩ := h.chain
  exact ⟨j.driver.measured,j.prepared.input⟩

theorem enough (ok : LinuxSeed.verify seed = true) :
    Enough seed other (es ++ [ev]) ↔ peak seed fuel ev.before ≤ other := by
  rw [← audit_exact ok h.measured.2 h.measured.1]
  refine ⟨fun clear => clear ev (List.mem_append_right _ (.head _)) h.last,?_⟩
  intro pass item hit cmd
  rcases List.mem_append.mp hit with prev | last
  · exact (h.prefix_free _ prev cmd).elim
  cases List.mem_singleton.mp last
  exact pass

theorem retarget (ok : LinuxSeed.verify seed = true) (pass : audit seed other ev.before = true) :
    Transaction seed other e world r files p s z es ev snap file := by
  obtain ⟨_,_,_,front,⟨_,built,j⟩,eq⟩ := h.chain
  exact ⟨_,_,_,front,⟨_,built,j.retarget ok pass⟩,eq⟩

/-- Retain this candidate and exact pre-call event list. This is not a
new proof-driver run with a fictitious all-zero reply. -/
theorem short (ok : LinuxSeed.verify seed = true) (low : other < peak seed fuel ev.before) :
    ∃ t, ev.before = sent t ∧ PendingAudit seed other e world r files p s t es := by
  have bad := (ProofDriver.Budget.incomplete_exact ok h.measured.2 h.measured.1).mpr low
  obtain ⟨_,_,_,front,⟨_,built,j⟩,eq⟩ := h.chain
  obtain ⟨t,path,copy,mem⟩ := j.copied
  rw [mem] at bad
  exact ⟨t,mem,_,_,_,_,_,front,⟨⟨_,built,path,copy⟩,bad⟩,eq⟩

end Transaction

/-- The original implementation and the new one have exactly the same
machine inputs and outputs on every nested slot. -/
private theorem transport_event (old : Service seed fuel e world ev)
    (ran : Execution seed w fuel e world ev ip x exit y)
    (ok : LinuxSeed.verify seed = true) (enough : ev.command = 21 → audit seed other ev.before = true) :
    Service seed other e world ev ∧ Execution seed w other e world ev ip x exit y := by
  by_cases proof : ev.command = 21
  · have pass := enough proof
    obtain ⟨files,p,s,z,src,j⟩ : ∃ files p s z, ProofGate.From true files p ∧ Judged seed fuel p s z ev := by
      cases old with
      | fresh call => exact (call.not_proof proof).elim
      | read a | bad a | malformed _ _ a => have := a.command; omega
      | vector call => have := call.command; omega
      | proof src j => exact ⟨_,_,_,_,src,j⟩
    refine ⟨.proof src (j.retarget ok pass),?_⟩
    cases ran with
    | fresh call => exact (call.not_proof proof).elim
    | read a | bad a | malformed a => have := a.command; omega
    | vector call => have := call.command; omega
    | @proof frame _ _ run =>
      obtain ⟨_,_,_,_,nested,_,_,direct⟩ := run.ran
      obtain ⟨_,next⟩ := direct.retarget ok j.prepared.input j.driver.measured pass
      obtain ⟨_,addr,inner,_⟩ := next.implemented
      have here := nested.launched.slot
      rw [proof] at here
      cases Nat.add_left_cancel (Option.some.inj (addr.symm.trans here))
      exact .proof proof ⟨_,_,_,_,⟨nested.launched,inner,nested.returned,nested.restore,nested.memory,
        nested.endpoint⟩,_,_,next⟩
  constructor
  · cases old with
    | fresh call => exact .fresh call
    | read a => exact .read a
    | bad a => exact .bad a
    | malformed rd wr a => exact .malformed rd wr a
    | vector a => exact .vector a
    | proof _ j => exact (proof j.driver.command).elim
  cases ran with
  | fresh call body => exact .fresh call body
  | read a run => exact .read a run
  | bad a run => exact .bad a run
  | malformed a run => exact .malformed a run
  | vector a run => exact .vector a run
  | proof cmd => exact (proof cmd).elim

theorem thread_retarget {start stop : Nat} {prior : List Event}
    (path : thread seed w fuel e world prior start x stop y es)
    (ok : LinuxSeed.verify seed = true) (enough : Enough seed other es) :
    thread seed w other e world prior start x stop y es :=
  path.transport fun _ _ _ _ _ _ hit h ran => transport_event h ran ok (enough _ hit)

theorem Invoked.retarget (run : Invoked seed fuel e world d ev ip x y es z)
    (enough : Enough seed other es) : Invoked seed other e world d ev ip x y es z := by
  obtain ⟨_,_,_,call,ret⟩ := run.ran
  have next := thread_retarget call.interior call.launched.verified enough
  exact ⟨_,_,_,⟨call.launched,next,call.returned,call.restore,call.memory,call.endpoint⟩,ret⟩

end FormLang.Stage2.HostedCompile
