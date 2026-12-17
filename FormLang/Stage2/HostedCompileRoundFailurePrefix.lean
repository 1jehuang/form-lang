import FormLang.Stage2.HostedCompileRounds

/-!
# Reaching a resolver round without assuming a successful load

The root and each completed batch come from the same mount. Between batches
the compiler resets and invokes slot 9 on precisely the files acquired so far.
The last resolver call is left to the continuation, which can also fail.
-/
namespace FormLang.Stage2.HostedCompile.Resolve
open SelfHost SelfHost.Stage1 ProofDriver
open Artifact (Bytes codes)
open ProofImports (File Snapshot)
open ProofInbox (Batch Directory First Observations Path ReadRounds Root observations)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)

variable {seed : Bytes} {e : Inputs} {world : Directory} {r : Root} {s : St}
  {obs : Observations} {q : Path} {files before more : List File}

theorem roundSnapshot (rounds : ReadRounds obs q r files) : Snapshot true files := by
  cases rounds with
  | first first => exact first.snapshot
  | retry _ batch => exact batch.snapshot

/-- Propagate a failing continuation back through the same completed reads. -/
theorem load_none_of_rounds (rounds : ReadRounds obs q r files)
    (tail : ProofInbox.Trace obs r.dir files none) : ProofInbox.load obs q = none := by
  induction rounds with
  | first first => exact ProofInbox.load_none_iff.mpr (.inr ⟨r,_,first,tail⟩)
  | retry _ batch ih => exact ih (.retry batch tail)

theorem load_none_of_step (rounds : ReadRounds obs q r files)
    (stuck : ProofInbox.step obs r.dir (ProofInbox.cursor files) = none) :
    ProofInbox.load obs q = none := by
  have fits : ProofInbox.Fits files := by
    cases rounds with
    | first first => exact first.fits
    | retry _ batch => exact batch.fits
  obtain ⟨bad,noBatch⟩ := (ProofInbox.step_none_iff fits).mp stuck
  exact load_none_of_rounds rounds (.reject bad noBatch)

structure ReachedRounds (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (files : List File) (s t : St) (es : List Event) : Prop extends Held t e.path r files where
  path : Run B.entry s B.resolve t es
  calls : Schedule seed e world (names e.path r.dir files) es
  args : Arguments s t
  commands : RoundCommands (observations e.env) e.path r files (es.map HostPort.Event.command)

private theorem names_append (snap : Snapshot true files) (path dir : Path) (more : List File) :
    names path dir (files ++ more) = names path dir files ++ filesAt dir more := by
  cases files with
  | nil => exact (snap.nonempty rfl).elim
  | cons => simp only [List.cons_append,names,filesAt,List.map_append]

/-- Stop at `B.resolve` after any number of successful retry batches,
without making a prediction about the answer on the current snapshot. -/
theorem reachRounds (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (initial : Initial e r s)
    (rounds : ReadRounds (observations e.env) e.path r files) :
    ∃ t es, ReachedRounds seed e world r files s t es := by
  induction rounds with
  | first first =>
    obtain ⟨t,ev,entry⟩ := rootRead page wr mount initial first
    refine ⟨t,[ev],entry.toHeld,entry.path,.file entry.read .nil,entry.args,?_⟩
    rw [List.map_singleton,entry.read.command]
    exact .first first
  | @retry prior more rounds batch ih =>
    obtain ⟨u,es,front⟩ := ih
    have snap := roundSnapshot rounds
    obtain ⟨v,fs,call⟩ := attempt ok front.toHeld snap
    obtain ⟨ask,queue⟩ := call.ask batch
    obtain ⟨t,gs,path,calls,held,args,cmds⟩ := fillCommands (seed := seed) page wr mount rounds
      (before := []) (more := more) batch (by simpa using queue)
    have start : resume more = B.request := by
      have ne := batch.fresh.1
      cases more with
      | nil => exact (ne rfl).elim
      | cons => rfl
    rw [start] at path
    rw [List.append_nil] at held
    refine ⟨t,_,held,front.path.trans (ask.trans path),?_,front.args.trans (call.args.trans args),?_⟩
    · rw [names_append snap]
      exact front.calls.append (.prepend call.localCalls calls)
    · rw [List.map_append,List.map_append,call.commands,cmds]
      exact .retry front.commands batch

end FormLang.Stage2.HostedCompile.Resolve
