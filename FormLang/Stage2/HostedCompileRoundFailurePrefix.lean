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

/-- The command projection up to, but not including, the next resolver call.
Each retry is followed by exactly one slot 20 call per requested sibling. -/
inductive RoundCommands (obs : Observations) (q : Path) (r : Root) :
    List File → List Nat → Prop where
  | first {src} : First obs q r src → RoundCommands obs q r [(codes r.stem,src)] [20]
  | retry {files more cmds} : RoundCommands obs q r files cmds → Batch obs r.dir files more →
      RoundCommands obs q r (files ++ more) (cmds ++ ([1,9] ++ List.replicate more.length 20))

structure ReachedRounds (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (files : List File) (s t : St) (es : List Event) : Prop extends Held t e.path r files where
  path : Run B.entry s B.resolve t es
  calls : Schedule seed e world (names e.path r.dir files) es
  args : Arguments s t
  commands : RoundCommands (observations e.env) e.path r files (es.map HostPort.Event.command)

-- Strengthen `fill` with a command equality. A `Schedule` alone permits
-- additional local calls between the sibling reads.
private theorem fillCommands (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (prior : ReadRounds (observations e.env) e.path r files)
    (batch : Batch (observations e.env) r.dir files (before ++ more))
    (h : Queue s e.path r (files ++ before) more) :
    ∃ t es, Run (resume more) s B.resolve t es ∧ Schedule seed e world (filesAt r.dir more) es ∧
      Held t e.path r (files ++ before ++ more) ∧ Arguments s t ∧
      es.map HostPort.Event.command = List.replicate more.length 20 := by
  induction more generalizing before s with
  | nil =>
    rw [List.append_nil]
    exact ⟨s,[],Run.refl,.nil,h.toHeld,fun _ _ => rfl,rfl⟩
  | cons f rest ih =>
    obtain ⟨name,src⟩ := f
    obtain ⟨u,ev,path,read,next,args⟩ := advance page wr mount (locate prior batch) h
    rw [List.append_assoc] at next
    obtain ⟨t,es,tail,order,last,kept,cmds⟩ := ih (before := before ++ [(name,src)])
      (by simpa only [List.append_assoc,List.singleton_append] using batch) next
    refine ⟨_,ev :: es,path.trans tail,.file read order,?_,args.trans kept,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using last
    · rw [List.map_cons,read.command,cmds,List.length_cons,List.replicate_succ]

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
