import FormLang.Stage2.ProofPipeline

/-! Consumption of the installed directory entry, not just the requested
or predicted ELF. The checked quotation, the staged and reloaded bytes,
both compiler returns, every mandatory checker call and a separate cold
application execution share a source plan. The source files are resolved
in the snapshot *before* the rename, even if the destination is an alias. -/
namespace FormLang.Stage2.ProofGate.Scalar
open Artifact (Bytes)
open NativeBootstrap NativeTrapRun
open HostPath (Parts)
open ProofInbox (regular)
open ProofDriver (RAM)
open LinuxExec (State)
open ProofSource (Plan)

universe u
variable {b : Host} {files : Files} {cs : List Nat} {y : State} {cells : RAM}
  {p : Plan} {bs file : Bytes} {h : RAM} {after : Bool × HostPath.Files} {s : Parts}

abbrev Host.read (b : Host) (after : Bool × HostPath.Files) (s : Parts) :=
  after.2 (b.target.store.pin s.parent) s.name

/-- An unmodified caller argument below the ELF copy or beyond the
largest accepted ELF copy. The filename length and dot guards are *not*
part of this condition. -/
structure Argument (b : Host) (s : Parts) : Prop where
  path : HostPath.Through (LinuxPath.ram b.target.buf.layout b.target.buf.ram) b.target.ptr s.raw
  split : s.Separated
  lo : 100000 ≤ b.target.ptr
  off : b.target.ptr + s.raw.length < 3700000 ∨ 3946784 ≤ b.target.ptr

theorem Argument.candidate {m : RAM} {n : Nat} (arg : Argument b s)
    (cand : HostFile.candidate m n = some bs)
    {t : Parts} (sent : Egress.Issued b.target b.seed m bs b.req t after) : t = s := by
  have hi := (HostFile.candidate_exact.mp cand).2.1.2
  change m 5242879 ≤ 5489664 at hi
  have bound : NativePublication.count m ≤ 246784 := by
    change m 5242879 - 5242880 ≤ 246784; omega
  have law := Egress.split cand arg.path arg.split arg.lo (by have := arg.off; omega)
  rw [sent.ready] at law
  split at law
  · exact (Prod.mk.inj (Option.some.inj law)).1
  · cases law

theorem Argument.same (arg : Argument b s) (a : b.jobs files cs y p bs h)
    {t : Parts} (sent : Egress.Issued b.target b.seed (b.mem y) bs b.req t after) : t = s :=
  arg.candidate a.candidate sent

/-- A rejection prior to service cannot affect even the temporary name.
The final disjunct retains the *actual* cleanup and orphan classification. -/
theorem Result.failed (result : Result.{u} b after) (no : after.1 = false) :
    after = b.unchanged ∨ ∃ files cs y cells p bs h s,
      Jobs.{u} b files cs y cells p bs h ∧ b.pass p h bs = true ∧
      Egress.Issued b.target b.seed (b.mem y) bs b.req s after ∧
      b.read after s = b.read b.unchanged s := by
  cases result with
  | served jobs ok run =>
    cases run with
    | invalid => exact .inl rfl
    | issued sent => exact .inr ⟨_,_,_,_,_,_,_,_,jobs,ok,sent,sent.entry.trans (ite_eq_right (by simp [no]))⟩
  | _ => exact .inl rfl

theorem Result.preserved (result : Result.{u} b after) (no : after.1 = false) (arg : Argument b s) :
    b.read after s = b.read b.unchanged s := by
  rcases result.failed no with rfl | ⟨_,_,_,_,_,_,_,_,jobs,_,sent,eq⟩
  · rfl
  rw [arg.same jobs.launch sent] at eq; exact eq

/-- A certificate for the actual bytes found by the consumer. -/
structure Installed (b : Host) (after : Bool × HostPath.Files) (s : Parts) (file : Bytes) : Prop where
  success : after.1 = true
  entry : b.read after s = some file
  written : b.target.obs.stage.contents = file
  reference : ∀ u, b.req.ref = .supplied u → u.contents = file
  unique : ∀ seed t other, receiptAny seed (regular b.world) b.reads.path t other = true →
    seed = b.seed ∧ other = file
  execution : ∃ files cs y cells p h ast xs,
    Jobs.{u} b files cs y cells p file h ∧ b.pass p h file = true ∧
    Egress.Issued b.target b.seed (b.mem y) file b.req s after ∧
    Egress.Committed b.target.buf (b.target.plan b.seed (b.mem y) s) s ∧
    Allowed b.seed b.world b.reads.path (evidence p h b.io) b.req file ∧
    CheckedHeap.{u} p (view p (b.mem y)) h b.io ∧
    NativeFileProtocol.extract cells cs.length = some file ∧
    ScalarImage.{u} files cs (evidence p h b.io) file (b.mem y) p ast xs ∧
    ScalarImage.{u} files cs (evidence p h b.io) file cells p ast xs ∧
    view p (b.mem y) = view p cells

theorem Jobs.installed (jobs : Jobs.{u} b files cs y cells p bs h) (gate : b.pass p h bs = true)
    (sent : Egress.Issued b.target b.seed (b.mem y) bs b.req s after) (yes : after.1 = true) :
    Installed.{u} b after s bs := by
  obtain ⟨_,allow⟩ := jobs.gate.mp gate
  obtain ⟨entry,same,_,commit,_,ref⟩ := sent.committed yes
  obtain ⟨_,rv,q,ast,xs,ximage,rimage,quotes⟩ := jobs.link.images.{u} allow
  have eq := jobs.launch.source.unique ximage.verified.source
  subst q
  have heap := (jobs.report.sound (approved_iff.mp gate).1).2
  exact ⟨yes,entry,same,ref,fun _ _ _ other => receiptAny_unique other allow.1,
    files,cs,y,cells,p,h,ast,xs,jobs,gate,sent,commit,allow,heap,rv,ximage,rimage,quotes⟩

theorem Result.installed (result : Result.{u} b after) (yes : after.1 = true) :
    ∃ s file, Installed.{u} b after s file := by
  cases result with
  | served jobs gate ran =>
    obtain ⟨s,sent,_⟩ := ran.consumed yes
    exact ⟨s,_,jobs.installed gate sent yes⟩
  | _ => exact False.elim (Bool.false_ne_true yes)

/-- No choice of a different receipt, output name or post-state is
possible when applying the execution results to this lookup. -/
theorem Result.consumed (result : Result.{u} b after) (yes : after.1 = true) (arg : Argument b s)
    (lookup : b.read after s = some file) : Installed.{u} b after s file := by
  obtain ⟨t,f,ok⟩ := result.installed yes
  obtain ⟨_,_,_,_,_,_,_,_,jobs,_,sent,_⟩ := ok.execution
  have eq := arg.same jobs.launch sent
  subst t
  cases Option.some.inj (ok.entry.symm.trans lookup)
  exact ok

theorem Installed.cold (h : Installed.{u} b after s file) :
    ∃ files cs y cells p ram ast xs,
      Jobs.{u} b files cs y cells p file ram ∧
      ScalarImage.{u} files cs (evidence p ram b.io) file cells p ast xs ∧
      Application ast file ∧ Runnable ast file := by
  obtain ⟨_,_,_,_,_,_,_,_,jobs,_,_,_,_,_,_,_,image,_⟩ := h.execution
  exact ⟨_,_,_,_,_,_,_,_,jobs,image,image.application,image.runnable⟩

/-- Full fail-stop result. The checked-return premise is per reached
job on the actual dirty-RAM setup, never a promise of a successful job. -/
theorem Setup.end_to_end (setup : Setup b)
    (calls : Calls b fun h => ProofDriver.CheckedCalls b.seed h b.io) :
    Survey b.seed b.reads ∧ ∃ after, Result.{u} b after ∧
      (after.1 = false → ∀ s, Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ s file, Installed.{u} b after s file) := by
  obtain ⟨survey,out,result⟩ := setup.run.{u} calls
  exact ⟨survey,out,result,fun no _ => result.preserved no,result.installed⟩

end FormLang.Stage2.ProofGate.Scalar
