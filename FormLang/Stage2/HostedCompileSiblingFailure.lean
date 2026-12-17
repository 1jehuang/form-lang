import FormLang.Stage2.HostedCompileSiblingFailureBatch

/-! From the resolver's entry to the terminal sibling read. A batch reply
is enough to start the queue, without assuming that the batch can be
filled. Its length includes even the fields after the failed one. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open SelfHost (At)
open ProofInbox (Directory Path Root observations wire sibling ReadRounds)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems)
open ProofJobs (Cells)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
open Artifact (Bytes)

variable {seed : Bytes} {e : Inputs} {world : Directory} {q : Path} {r : Root} {s t : St}
  {files before more : List File} {name : Cells} {later : List Cells} {es : List Event} {ev : Event}

/-- The raw counterpart of `Attempt.ask`: only names occur in the wire.
It does not require `Allowed` or a successful read at any position. -/
theorem Attempt.askWire (h : Attempt seed q r files s t es)
    (asked : ProofImports.run true files = .error (.batch (stems more))) :
    Run B.resolve s B.request (asking t) es ∧ Queue (asking t) q r files more := by
  have width := batchWireWidth asked
  obtain ⟨shape,pos,_⟩ := ProofInbox.request_frame asked
  change answer files = _ at shape
  have code := h.status
  have len := h.count
  have data := h.payload
  rw [shape] at code len data
  change t.regs R.w = (wire (stems more)).length at len
  have start := h.serial
  have go := begin_batch h.kind start h.budget (by omega) (by omega)
  refine ⟨h.path.thenSilent ((retry code).thenSilent go),
    ⟨h.toFixed.keep ?_ (fun _ _ => rfl),h.data,h.free,h.left⟩,
    Nat.le_of_eq start.symm,congrArg (t.regs R.serial + ·) len.symm,?_,?_⟩
  · intro a ok
    have dif : a ≠ R.last ∧ a ≠ R.start := by
      constructor <;> rintro rfl <;> revert ok <;> unfold live <;> decide
    simp only [asking,setReg,HostPort.setReg,ite_eq_right dif.1,ite_eq_right dif.2]
  · change t.regs R.serial + t.regs R.w ≤ _
    omega
  · change At t.mem (t.regs R.serial) _
    rw [start]; exact data

structure SiblingStopped (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (before : List File) (name : Cells) (s t : St) (es : List Event) (ev : Event) : Prop
    extends SiblingHalt e world (sibling r.dir name) s t ev where
  path : Run B.resolve s B.halt t (es ++ [ev])
  calls : Schedule seed e world (filesAt r.dir before) es
  commands : es.map HostPort.Event.command = [1,9] ++ List.replicate before.length 20

/-- A reset, a resolver invocation, the successful prefix, and the final
read. There is no second resolver invocation or call for a later field. -/
theorem failSibling (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedSibling e r files before name later) (h : Held s e.path r files) :
    ∃ t es ev, SiblingStopped seed e world r before name s t es ev := by
  obtain ⟨u,es,call⟩ := attempt ok h (ProofImports.run_batch bad.asked).1
  -- These bodies are phantom queue indices. Only their names are in RAM.
  let rest : List File := later.map (fun a => (a,[]))
  let pending : List File := before ++ (name,[]) :: rest
  have names : stems pending = stems before ++ name :: later := by
    simp [pending,rest,stems,Function.comp_def]
  obtain ⟨ask,queue⟩ := call.askWire (more := pending) (by rw [names]; exact bad.asked)
  have start : Queue (asking u) e.path r (files ++ []) pending := by
    rw [List.append_nil]; exact queue
  obtain ⟨t,tail,ev,path,calls,halt,commands⟩ := bad.stop (seed := seed) (prior := [])
    (todo := before) (unused := []) (more := rest) rounds page wr mount rfl start
  refine ⟨t,es ++ tail,ev,halt.prepend call.args,?_,.prepend call.localCalls calls,?_⟩
  · rw [List.append_assoc]; exact ask.trans path
  · rw [List.map_append,call.commands,commands]

theorem SiblingStopped.nonzero (h : SiblingStopped seed e world r before name s t es ev) :
    t.mem 75 ≠ 0 := by
  have := h.status
  omega

end FormLang.Stage2.HostedCompile.Resolve
