import FormLang.Stage2.ProofVectorPipeline

/-! Publication and use of a mixed scalar/vector executable. A read at
an independent destination argument recovers the actual patched file,
including the exact suffix used for fetched instructions. On refusal the
entry is unchanged, even if an unused staging file survived cleanup. -/
namespace FormLang.Stage2.ProofGate.Vector
open Artifact (Bytes)
open Scalar (Host Argument)
open SimdGuest.Host (Window)
open ProofDriver (Trace Monitored)
open HostPath (Parts)
open ProofInbox (regular)

universe u
variable {b : Host} {v : Window} {d : Batch} {t : Trace} {s : Parts}
  {after : Bool × HostPath.Files} {file : Bytes} {files : Files} {ws cs : List Nat}

theorem Result.failed (result : Result.{u} b v after) (no : after.1 = false) :
    after = b.unchanged ∨ ∃ d t s, Jobs.{u} b v d t ∧ d.allow b = true ∧
      Egress.Issued b.target b.seed (d.mem v) d.file b.req s after ∧
      b.read after s = b.read b.unchanged s := by
  cases result with
  | denied => exact .inl rfl
  | served jobs ok run =>
    cases run with
    | invalid => exact .inl rfl
    | issued sent => exact .inr ⟨_,_,_,jobs,ok,sent,sent.entry.trans (ite_eq_right (by simp [no]))⟩

theorem Result.preserved (result : Result.{u} b v after) (no : after.1 = false) (arg : Argument b s) :
    b.read after s = b.read b.unchanged s := by
  rcases result.failed no with eq | ⟨_,_,_,jobs,_,sent,same⟩
  · rw [eq]
  rw [arg.candidate jobs.origin.copied.candidate sent] at same
  exact same

/-- The job trace identifies the one stream derived from these two
reservations, not an arbitrary cold run with an equal file. -/
structure Installed (b : Host) (v : Window) (after : Bool × HostPath.Files) (s : Parts)
    (file : Bytes) : Prop where
  success : after.1 = true
  entry : b.read after s = some file
  written : b.target.obs.stage.contents = file
  reference : ∀ u, b.req.ref = .supplied u → u.contents = file
  unique : ∀ seed tr other, receiptAny seed (regular b.world) b.reads.path tr other = true →
    seed = b.seed ∧ other = file
  execution : ∃ d t, Jobs.{u} b v d t ∧ d.allow b = true ∧ d.file = file ∧
    Egress.Issued b.target b.seed (d.mem v) file b.req s after ∧
    Egress.Committed b.target.buf (b.target.plan b.seed (d.mem v) s) s ∧
    Allowed b.seed b.world b.reads.path (d.receipt b) b.req file ∧
    CheckedHeap.{u} d.plan (d.snapshot v) d.jobs b.io ∧
    ProofVector.Verified d.files (d.receipt b) file d.plan d.program d.cold d.rows
      d.packet d.image d.body

theorem Jobs.installed (jobs : Jobs.{u} b v d t) (gate : d.allow b = true)
    (sent : Egress.Issued b.target b.seed (d.mem v) d.file b.req s after) (yes : after.1 = true) :
    Installed.{u} b v after s d.file := by
  obtain ⟨verdict,allow⟩ := jobs.gate.mp gate
  obtain ⟨entry,same,_,commit,_,ref⟩ := sent.committed yes
  have heap := (jobs.decision.passed.mp verdict).2.2
  exact ⟨yes,entry,same,ref,fun _ _ _ other => receiptAny_unique other allow.1,
    d,t,jobs,gate,rfl,sent,commit,allow,heap,jobs.verified verdict⟩

theorem Result.installed (result : Result.{u} b v after) (yes : after.1 = true) :
    ∃ s file, Installed.{u} b v after s file := by
  cases result with
  | denied => exact False.elim (Bool.false_ne_true yes)
  | served jobs gate ran =>
    obtain ⟨_,sent,_⟩ := ran.consumed yes
    exact ⟨_,_,jobs.installed gate sent yes⟩

theorem Result.consumed (result : Result.{u} b v after) (yes : after.1 = true) (arg : Argument b s)
    (lookup : b.read after s = some file) : Installed.{u} b v after s file := by
  obtain ⟨w,f,ok⟩ := result.installed yes
  obtain ⟨_,_,jobs,_,rfl,sent,_⟩ := ok.execution
  have eq := arg.candidate jobs.origin.copied.candidate sent
  subst w
  cases Option.some.inj (ok.entry.symm.trans lookup)
  exact ok

/-- Mixed-machine simulation, reflection, fault and unbounded path
lemmas can now be used directly on the freshly read suffix. -/
theorem Installed.cold (h : Installed.{u} b v after s file) :
    ∃ d t, Jobs.{u} b v d t ∧
      NativeFileProtocol.extract (d.mem v) d.program.text.length = some file ∧
      NativeFileProtocol.extract (ProofVector.post d.program d.cold) d.program.text.length = some file ∧
      (d.snapshot v).image = d.rows.flatten ∧
      Simd.VectorMixed.Correct d.program.image d.image (file.drop 0x5000) := by
  obtain ⟨_,_,jobs,_,rfl,_,_,_,_,ok⟩ := h.execution
  have data := jobs.origin.copied
  exact ⟨_,_,jobs,data.linux,data.cold,data.isa,ok.correct⟩

theorem Setup.end_to_end (setup : Setup b v) (selection : attempt b = some (files,ws,cs))
    (calls : ∀ ⦃d⦄, Origin b v d → ∃ t, Monitored b.seed d.jobs b.io t) :
    Survey b.seed b.reads ∧ ∃ after, Result.{u} b v after ∧
      (after.1 = false → ∀ s, Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ s file, Installed.{u} b v after s file) := by
  obtain ⟨_,origin,_⟩ := setup.begin selection
  obtain ⟨_,checked⟩ := calls origin
  obtain ⟨_,result⟩ := origin.finish.{u} setup checked
  exact ⟨setup.mounted.survey,_,result,fun no _ => result.preserved no,result.installed⟩

end FormLang.Stage2.ProofGate.Vector
