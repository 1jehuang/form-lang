import FormLang.Stage2.HostedCompileRoundFailurePrefix

/-!
# Non-retry resolution failures on the ordinary compiler path

Classify failure using only the source observations and the import traversal.
The real compiler follows the completed rounds, makes the final slot 9 call,
and halts with the corresponding diagnostic. A missing sibling that still
needs to be read is a request, not a terminal resolver error.
-/
namespace FormLang.Stage2.HostedCompile.Resolve
open SelfHost SelfHost.Stage1 ProofDriver
open Artifact (Bytes)
open ProofImports (File run)
open ProofInbox (Directory Observations Path ReadRounds Root observations)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)

variable {obs : Observations} {q : Path} {r : Root} {files : List File}

/-- A root and zero or more complete batches, then a source-level refusal.
No access to the guest state or a predicted command trace is required. -/
structure RoundFailure (obs : Observations) (q : Path) (r : Root) (files : List File) : Prop where
  rounds : ReadRounds obs q r files
  reason : run true files = .error .badImport ∨ run true files = .error .cycle ∨
    run true files = .error .depth

theorem RoundFailure.status (h : RoundFailure obs q r files) :
    2 ≤ (answer files).1 ∧ (answer files).1 ≤ 4 := by
  rcases h.reason with bad | bad | bad <;> rw [answer,bad] <;> decide

/-- Exhaustive for reached non-retry errors. Status 5 would mean a bad
snapshot, impossible after the root or any complete retry batch. -/
theorem roundFailure_iff : RoundFailure obs q r files ↔
    ReadRounds obs q r files ∧ 2 ≤ (answer files).1 := by
  refine ⟨fun h => ⟨h.rounds,h.status.1⟩,?_⟩
  rintro ⟨rounds,bad⟩
  refine ⟨rounds,?_⟩
  unfold answer at bad
  cases found : run true files with
  | ok pair =>
    rw [found] at bad
    cases pair
    exact ((by decide : ¬ 2 ≤ 0) bad).elim
  | error stop =>
    cases stop with
    | batch =>
      rw [found] at bad
      exact ((by decide : ¬ 2 ≤ 1) bad).elim
    | badImport => exact .inl rfl
    | cycle => exact .inr (.inl rfl)
    | depth => exact .inr (.inr rfl)
    | badSnapshot => exact (ProofImports.bad_snapshot_iff.mp found (roundSnapshot rounds)).elim

/-- Being unresolved alone is insufficient: a resolver request may yet
succeed, or fail later within a read. Exclude requests, not just good batches. -/
theorem roundFailure_iff_unresolved : RoundFailure obs q r files ↔
    ReadRounds obs q r files ∧ ProofImports.resolve true files = none ∧
      ¬ ∃ names, run true files = .error (.batch names) := by
  rw [roundFailure_iff]
  unfold answer ProofImports.resolve
  cases run true files with
  | ok pair => cases pair; simp [ProofImports.publish,Except.toOption]
  | error stop => cases stop <;> simp [ProofImports.publish,Except.toOption]

theorem RoundFailure.load_none (h : RoundFailure obs q r files) : ProofInbox.load obs q = none := by
  obtain ⟨rounds,unresolved,noRequest⟩ := roundFailure_iff_unresolved.mp h
  exact load_none_of_rounds rounds (.reject (ProofImports.resolve_none_iff.mp unresolved)
    (fun ⟨_,batch⟩ => noRequest ⟨_,batch.requested⟩))

variable {seed : Bytes} {e : Inputs} {world : Directory} {s t : St} {es : List Event}

structure RoundRejected (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (files : List File) (s t : St) (es : List Event) : Prop where
  source : RoundFailure (observations e.env) e.path r files
  path : Run B.entry s B.halt t es
  calls : Schedule seed e world (names e.path r.dir files) es
  args : Arguments s t
  commands : ∃ prior, RoundCommands (observations e.env) e.path r files prior ∧
    es.map HostPort.Event.command = prior ++ [1,9]
  status : t.regs R.code = (answer files).1
  diag : t.mem 75 = 21 + (answer files).1

theorem RoundRejected.range (h : RoundRejected seed e world r files s t es) :
    21 ≤ t.mem 75 ∧ t.mem 75 ≤ 27 := by
  have := h.source.status
  rw [h.diag]
  omega

theorem RoundRejected.diagnostics (h : RoundRejected seed e world r files s t es) :
    (run true files = .error .badImport ∧ t.mem 75 = 23) ∨
    (run true files = .error .cycle ∧ t.mem 75 = 24) ∨
    (run true files = .error .depth ∧ t.mem 75 = 25) := by
  rcases h.source.reason with bad | bad | bad
  · exact .inl ⟨bad,by rw [h.diag,answer,bad]; rfl⟩
  · exact .inr (.inl ⟨bad,by rw [h.diag,answer,bad]; rfl⟩)
  · exact .inr (.inr ⟨bad,by rw [h.diag,answer,bad]; rfl⟩)

private theorem failure_args (s : St) : Arguments s (failure s) := by
  intro i cell
  unfold failure
  split
  · rfl
  · change Isa.upd s.mem 75 (21 + s.regs R.code) i = s.mem i
    unfold DriverWord at cell
    rw [Isa.upd,ite_eq_right (by omega)]

/-- The terminal attempt extends the very same entry trace and scheduled
reads, with just a reset and resolver call and no further file requests. -/
theorem rejectRounds (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (initial : Initial e r s)
    (bad : RoundFailure (observations e.env) e.path r files) :
    ∃ t es, RoundRejected seed e world r files s t es := by
  obtain ⟨u,es,front⟩ := reachRounds ok page wr mount initial bad.rounds
  obtain ⟨v,fs,call⟩ := attempt ok front.toHeld (roundSnapshot bad.rounds)
  obtain ⟨lo,hi⟩ := bad.status
  obtain ⟨path,diag,_⟩ := call.reject lo
  rw [ite_eq_right (Nat.not_lt.mpr hi)] at diag
  refine ⟨failure v,es ++ fs,bad,front.path.trans path,?_,
    front.args.trans (call.args.trans (failure_args v)),⟨_,front.commands,?_⟩,?_,diag⟩
  · have last : Schedule seed e world [] fs := by
      simpa using (Schedule.prepend (e := e) (world := world) call.localCalls .nil)
    simpa only [List.append_nil] using front.calls.append last
  · rw [List.map_append,call.commands]
  · unfold failure
    split <;> exact call.status

end FormLang.Stage2.HostedCompile.Resolve
