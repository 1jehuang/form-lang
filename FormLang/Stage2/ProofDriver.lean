import FormLang.Stage2.ProofDriverCoverage
import FormLang.Stage2.ProofDriverPrepare
import FormLang.Stage2.ProofDriverSource

/-! Slot 21 to the source replay gate. All returned checker observations
are indexed by *actual* calls, never by a list of expected successes. The
independent `corresponds` test is essential: the driver does not authenticate
parser results by itself. We work at the host algorithm boundary, not the
ported x86 implementation, reset service, parser implementation or delivery
of the source snapshot. `dispatch` and `authorize_iff` require no premise
about the final verdict. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs SelfHost
open ProofSource (Plan)
open Artifact (Bytes)

/-- No constraint on a virtual address outside the guest arena. -/
def Same (a b : RAM) := ∀ i, i < LinuxSeed.guestWords → a i = b i

/-- An actual return, on the entire reset/restaged checker RAM. Logic and
    affine observations come from the verified ELF execution semantics. For
    slot 11 a positive return must have a named-block heap trace with the
    same input and output RAM. A rejection requires no term success trace.
    No evidence about an uncalled checker or a skipped suffix is requested. -/
structure Returned (bs : Bytes) (h : RAM) (io : Ports) : Prop where
  special : ∀ j, Called h io j → (j.kind = 4 ∨ j.kind = 5) →
    ∃ w x, LinuxExec.Entry w x ∧ Same (LinuxExec.view w x).mem (restore h (frame h io j)) ∧
      LinuxExec.Reports bs (parser j.kind + 1) w x (checked h io j 524287)
  term : ∀ j, Called h io j → j.kind = 3 → checked h io j 524287 = 1 →
    ∃ m u left, Same m (restore h (frame h io j)) ∧ TermHeap.Accept m u left ∧
      Same (checked h io j) u.mem

variable {bs : Bytes} {h : RAM} {io : Ports} {big : Bool} {files : ProofGate.Files}
  {p : Plan} {j : Job}

private theorem reached (ok : verdict h io = 1) (hit : j ∈ (run h io).seen) :
    Called h io j ∧ checked h io j 524287 = 1 ∧
    524288 + (frame h io j).length ≤ LinuxSeed.guestWords := by
  obtain ⟨bound,seen⟩ := consumed (verdict_iff.mp ok)
  obtain ⟨pre,bit,_⟩ := attempt_iff.mp (seen.accepted j hit)
  have room := frame_room bound (List.all_eq_true.mp seen.valid j hit) pre
  exact ⟨⟨hit,pre⟩,bit,Nat.le_trans room.2.2.2 (by decide)⟩

theorem Same.input {m : RAM} (same : Same m (restore h (frame h io j)))
    (room : 524288 + (frame h io j).length ≤ LinuxSeed.guestWords) :
    At m 524288 (frame h io j) :=
  SelfHost.Stage1.At_frame checker_fresh.input fun i _ hi => same i (Nat.lt_of_lt_of_le hi room)

theorem Returned.observed (calls : Returned bs h io) (ok : verdict h io = 1)
    (hit : j ∈ (run h io).seen) (kind : j.kind = 4 ∨ j.kind = 5) :
    LinuxExec.Observed bs (parser j.kind + 1) (frame h io j) 1 := by
  obtain ⟨called,bit,room⟩ := reached ok hit
  obtain ⟨w,x,entry,same,report⟩ := calls.special j called kind
  rw [bit] at report
  exact ⟨w,x,entry,same.input room,report⟩

theorem Returned.heap (calls : Returned bs h io) (ok : verdict h io = 1)
    (hit : j ∈ (run h io).seen) (kind : j.kind = 3) :
    ∃ m u left, TermHeap.profile m = ProofTerms.mode (large (h 12012)) ∧
      At m 524288 (frame h io j) ∧ TermHeap.Accept m u left ∧
      Same (checked h io j) u.mem ∧ u.mem 524286 = j.names.length := by
  obtain ⟨called,bit,room⟩ := reached ok hit
  obtain ⟨m,u,left,same,path,result⟩ := calls.term j called kind bit
  refine ⟨m,u,left,?_,same.input room,path,result,?_⟩
  · rw [ProofTerms.profile_iff,same _ (by decide),checker_fresh.selected,large,beq_iff_eq]
  · rw [←result _ (by decide)]
    exact (attempt_iff.mp ((consumed (verdict_iff.mp ok)).2.accepted j hit)).2.2 kind

private theorem affine (verified : LinuxSeed.verify bs = true) (calls : Returned bs h io)
    (binding : Corresponds h io p) (ok : verdict h io = 1)
    (hit : j ∈ select 5 (run h io).seen) : AffineCheck.checkFrame (frame h io j) = true := by
  obtain ⟨f,line,same⟩ := affine_match_iff.mp (binding.affine j hit)
  obtain ⟨seen,kind⟩ := selected.mp hit
  have obs := calls.observed ok seen (.inr kind)
  rw [kind,←same] at obs
  rw [←same,AffineSource.check_iff_equation ((AffineSource.parse_iff ..).mpr line)]
  exact (LinuxExec.verified_affine_observed_iff verified line).mp obs

/-- The actual returned guest observations discharge the checker parts of
all three replay components on the same transcript and quoted snapshot. -/
theorem passed (verified : LinuxSeed.verify bs = true) (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) (calls : Returned bs h io)
    (binding : Corresponds h io p) (ok : verdict h io = 1) :
    ProofGate.Passed big p (snapshot h) (transcript h io p.emit.language) := by
  subst big
  have order := (projections src input ok).1
  obtain ⟨_,plan⟩ := src
  refine ⟨input.jobs.1.symm.trans plan.complete.2.1,(decode_iff.mp input.decoded).2,
    input.unpack.1,spans input.bounded,?_,?_,?_⟩
  · rw [order]
    exact equations_split.mpr ⟨binding.affine,fun _ hit => affine verified calls binding ok hit⟩
  · apply (LinuxExec.verified_logic_jobs_iff verified).mpr
    refine ⟨binding.logic,?_⟩
    intro w hit
    obtain ⟨k,seen,tag,rfl⟩ := selected_frame (kind := 4) hit
    have obs := calls.observed ok seen (.inl tag)
    rw [tag] at obs
    exact obs
  · apply ProofTerms.check_of_heap binding.terms
    intro w hit
    have mem : w ∈ frames h io 3 := List.mem_of_mem_head? hit
    obtain ⟨k,seen,tag,rfl⟩ := selected_frame mem
    obtain ⟨m,u,left,sel,here,path,_⟩ := calls.heap ok seen tag
    exact ⟨m,u,left,sel,here,path⟩

theorem replay (verified : LinuxSeed.verify bs = true) (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) (calls : Returned bs h io)
    (binding : Corresponds h io p) (ok : verdict h io = 1) :
    ProofGate.replay big files (snapshot h) (transcript h io p.emit.language) = true :=
  ProofGate.replay_iff.mpr ⟨p,src,passed verified profile src input calls binding ok⟩

private theorem binding_of_passed (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) (ok : verdict h io = 1)
    (pass : ProofGate.Passed big p (snapshot h) (transcript h io p.emit.language)) :
    Corresponds h io p := by
  subst big
  have aff := pass.affine
  rw [(projections src input ok).1] at aff
  exact ⟨(equations_split.mp aff).1,(ProofLogic.check_split.mp pass.logic).1,
    (ProofTerms.check_split.mp pass.terms).1⟩

/-- A separate auditor check. Never accept because a frame happens to be
well-formed or because the guest returned a set bit. Never ask a failed
run for any parser frames beyond its first fault. -/
def authorize (h : RAM) (io : Ports) (p : Plan) : Bool :=
  verdict h io == 1 && corresponds h io p

theorem authorize_iff (verified : LinuxSeed.verify bs = true) (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) (calls : Returned bs h io) :
    authorize h io p = true ↔ verdict h io = 1 ∧
      ProofGate.replay big files (snapshot h) (transcript h io p.emit.language) = true := by
  rw [authorize,Bool.and_eq_true,beq_iff_eq,corresponds_iff]
  apply and_congr_right
  intro ok
  refine ⟨fun binding => replay verified profile src input calls binding ok,?_⟩
  intro yes
  obtain ⟨q,origin,pass⟩ := ProofGate.replay_iff.mp yes
  cases src.unique origin
  exact binding_of_passed profile src input ok pass

/-- No positive-verdict or parser-success assumption. Every fault exposes
only the actual prefix. Otherwise the one final verdict covers all names
once, with independent parser correspondence *equivalent* to replay. -/
theorem dispatch (verified : LinuxSeed.verify bs = true) (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) (calls : Returned bs h io) :
    (verdict h io = 0 ∧ ∃ front j back f, p.emit.jobs = front ++ j :: back ∧
      (∀ k ∈ front, attempt h io k = none) ∧ attempt h io j = some f ∧
      run h io = ⟨front ++ [j],count front,some f⟩) ∨
    (verdict h io = 1 ∧ run h io = ⟨p.emit.jobs,p.n,none⟩ ∧
      ((run h io).seen.flatMap Job.names).Perm (p.source.decls.map ProofSource.Decl.name) ∧
      ((run h io).seen.flatMap Job.names).Nodup ∧ (∀ j ∈ p.emit.jobs, Called h io j) ∧
      (corresponds h io p = true ↔
        ProofGate.replay big files (snapshot h) (transcript h io p.emit.language) = true)) := by
  rcases input.outcome io with ⟨done,_⟩ | ⟨front,j,back,f,pos,first,fault,done⟩
  · have ok := verdict_iff.mpr (show (run h io).fault = none by rw [done])
    have iff := authorize_iff verified profile src input calls
    obtain ⟨_,plan⟩ := src
    have count := input.jobs.1.symm.trans plan.complete.2.1
    refine .inr ⟨ok,?_,?_,?_,(input.all (verdict_iff.mp ok)).2,?_⟩
    · rw [done,count]
    · rw [done]; exact plan.names
    · rw [done]; exact plan.complete.1
    · simpa [authorize,ok] using iff
  · exact .inl ⟨reject_iff.mpr (by rw [done]; simp),front,j,back,f,pos,first,fault,done⟩

end FormLang.Stage2.ProofDriver
