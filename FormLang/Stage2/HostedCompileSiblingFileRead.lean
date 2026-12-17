import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.HostedFileIngressResult
import FormLang.Stage2.HostPortPackTLB
import FormLang.Stage2.ProofDriverMemory

/-! Slot 23 at the sibling dispatch. The controller has already built the
name and the five header words. Its port store, not a fresh driver page,
provides the RAM from which the nested slot 20 invocation runs. -/
namespace FormLang.Stage2.HostedCompile.SiblingFile
open ProofInbox (Path Directory Request Fits guards guards_iff cursor sibling data limit
  ReadCall observations source)
open ProofInbox.Metadata (Inputs)
open ProofImports (File)
open ProofJobs (Cells)
open ProofGate.Ingress (Page)
open ProofDriver (RAM)
open HostedFile (WriteReplies)
open SelfHost (At)

structure Input (s : St) (name : Cells) (dir : Path) (fs : List File) : Prop where
  request : Request dir name
  clean : 0 ∉ dir
  fits : Fits fs
  guard : guards dir (cursor fs) name = true
  free : s.regs R.free = data (cursor fs) name
  left : s.regs R.left = (cursor fs).left
  order : s.regs R.start ≤ s.regs R.last
  words : HostPath.Through s.mem 200000 (sibling dir name)
  mode : s.mem 50000 = 2
  pathPtr : s.mem 50001 = 200000
  dataPtr : s.mem 50002 = data (cursor fs) name
  cap : s.mem 50003 = limit (cursor fs) name
  width : s.mem 50004 = 1

def before (m : RAM) := Isa.upd m 9999 20

def event (m reply : RAM) : Event := ⟨20,before m,reply⟩

variable {s : St} {e : Inputs} {name src : Cells} {dir : Path} {fs : List File}
  {world : Directory} {regs : Fin 21 → Nat} {wr : WriteReplies} {f : HostedFile.St} {es : List Event}

theorem handoff (s : St) (reply : RAM) :
    Run B.before_202 s B.after_202 (serve s reply) [event s.mem reply] :=
  Run.call reply Run.refl

theorem before_frame (m : RAM) (i : Nat) (caller : HostedFile.Caller i) : before m i = m i :=
  ite_eq_right (by have := caller.slots; omega)

theorem Input.low (h : Input s name dir fs) : 400000 ≤ s.regs R.free := by
  rw [h.free,data,cursor]; dsimp only; omega

theorem Input.high (h : Input s name dir fs) : data (cursor fs) name < 2497152 - 1 :=
  (guards_iff.mp h.guard).2.2.2

/-- The address excludes the root case. Reachability supplies both the
last-slash split and the NOFOLLOW policy, not a successful read. -/
theorem Input.ingress (h : Input s name dir fs)
    (call : ReadCall (observations e.env) e.path (sibling dir name)
      (data (cursor fs) name) (limit (cursor fs) name)) (g : Page) :
    HostedFile.Ingress.Request g e (sibling dir name) (data (cursor fs) name)
      (limit (cursor fs) name) (before s.mem) := by
  have ne : data (cursor fs) name ≠ 3500000 := by have := h.high; omega
  have mode : before s.mem 50000 = ProofGate.Ingress.op e (data (cursor fs) name) := by
    rw [ProofGate.Ingress.op,ite_eq_right (fun root => ne root.1)]; exact h.mode
  have ptr : before s.mem 50001 = ProofGate.Ingress.ptr g.root (data (cursor fs) name) := by
    rw [ProofGate.Ingress.ptr,ite_eq_right ne]; exact h.pathPtr
  refine ⟨mode,ptr,h.dataPtr,h.cap,h.width,?_,?_⟩
  · obtain ⟨p,raw,valid⟩ := ProofGate.Ingress.parts (g := g) call (fun root => (ne root).elim)
    have parts := HostPath.parts_exact.mpr ⟨raw,valid.separated⟩
    have cap : before s.mem 50003 ≤ 8388608 := Nat.le_trans (Nat.le_of_eq h.cap) call.bounds.2.2.2
    have header : HostPath.Header (before s.mem) :=
      ⟨by rw [mode]; exact (ProofGate.Ingress.mode ..).1,
        by rw [mode]; exact Nat.le_trans (ProofGate.Ingress.mode ..).2 (by decide),cap,.inl h.width⟩
    rw [HostPath.request_exact,parts,ptr,mode]
    refine ⟨header,?_,valid.window,valid.separated,valid.legal⟩
    rw [raw,ProofGate.Ingress.ptr,ite_eq_right ne]
    obtain ⟨clean,cells⟩ := HostPath.through_exact.mp h.words
    refine HostPath.through_exact.mpr ⟨clean,(HostedFile.cells_eq ?_).trans cells⟩
    intro i _
    exact ite_eq_right (show 200000 + i ≠ 9999 by omega)
  · have follow : e.follow (sibling dir name) = false :=
      (Inputs.request_follow call).trans (ite_eq_right ne)
    change LinuxMetadata.Request.mk (s.mem 50000 == 1) (s.mem 50002) (s.mem 50003) (s.mem 50004) = _
    rw [h.mode,h.dataPtr,h.cap,h.width,Inputs.request,follow]
    rfl

/-- `Honest.replies` is scoped to actual calls. A resolver batch and the
successful prefix before this field suffice, without assuming any later
field or even the current file succeeds. -/
theorem Input.call (h : Input s name dir fs) {r : ProofInbox.Root} {prior : List File}
    {earlier later : List Cells} (rounds : ProofInbox.ReadRounds (observations e.env) e.path r prior)
    (asked : ProofImports.run true prior = .error (.batch (earlier ++ name :: later)))
    (width : (ProofInbox.wire (earlier ++ name :: later)).length ≤ 786432)
    (prefixRead : earlier.foldlM (ProofInbox.readNext (observations e.env) r.dir) (cursor prior) =
      some (cursor fs)) (directory : dir = r.dir) :
    ReadCall (observations e.env) e.path (sibling dir name)
      (data (cursor fs) name) (limit (cursor fs) name) := by
  subst dir
  exact .next rounds asked width prefixRead h.guard

private theorem returned {m : RAM} {rd : HostedFile.ReadReplies} {a : HostPath.Parts} {n : Nat}
    (post : HostedFile.Post m rd wr f es) (accepted : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) (width : m 50004 = 1) (pass : f.mem 50005 = 1)
    (actual : f.mem 50006 = n) : HostedFile.report f.mem = .success n ∧
      ∀ i, HostedFile.Caller i → (i < m 50002 ∨ m 50002 + n ≤ i) → f.mem i = m i := by
  obtain ⟨u,v,_,_,rfl,_,entry,_,_,done⟩ := post.readCut _ accepted reading
  have ok := done.pass_iff.mp pass
  have count := done.count_eq pass
  rw [entry.width,width,Nat.div_one,actual,entry.count] at count
  have len := done.actual
  rw [ite_eq_left ok] at len
  constructor
  · rw [done.report_eq,ite_eq_left ok,← len,actual]
  · intro i caller away
    apply post.frame i caller
    rw [← count]; exact .inr (.inr away)

private theorem source_out {q : Path} {d m : Nat}
    (got : source (observations e.env) q d m = some src) :
    HostedFile.Ingress.out e q d m = some src ∧ src ≠ [] ∧ 0 ∉ src := by
  simp only [source,Option.bind_eq_bind] at got
  rw [← Option.bind_assoc] at got
  obtain ⟨xs,read,valid⟩ := Option.bind_eq_some_iff.mp got
  split at valid <;> try contradiction
  rename_i checked
  cases valid
  exact ⟨read,not_or.mp checked⟩

/-- `f.mem` is the entire RAM returned by the invocation, not an overlay
of an assumed payload on the old RAM. Its caller frame ends immediately
past the actual bytes. The compiler still has to append the terminator. -/
structure Receipt (s : St) (e : Inputs) (name : Cells) (dir : Path) (fs : List File)
    (world : Directory) (src : Cells) (regs : Fin 21 → Nat) (wr : WriteReplies)
    (f : HostedFile.St) (es : List Event) : Prop where
  input : Input s name dir fs
  call : ReadCall (observations e.env) e.path (sibling dir name)
    (data (cursor fs) name) (limit (cursor fs) name)
  dispatch : Run B.before_202 s B.after_202 (serve s f.mem) [event s.mem f.mem]
  file : HostedFile.Run HostedFile.B.entry ⟨regs,before s.mem⟩ HostedFile.B.halt f es
  post : HostedFile.Post (before s.mem) (HostedFile.Ingress.canonical (e.packet (sibling dir name))) wr f es
  result : HostedFile.Ingress.Result e world (sibling dir name) (data (cursor fs) name)
    (limit (cursor fs) name) f.mem
  outcome : HostedFile.Ingress.out e (sibling dir name) (data (cursor fs) name)
    (limit (cursor fs) name) = some src
  fileReport : HostedFile.report f.mem = .success src.length
  payload : At f.mem (s.regs R.free) src
  nonempty : src ≠ []
  noNul : 0 ∉ src
  size : src.length ≤ limit (cursor fs) name
  readFrame : ∀ i, HostedFile.Caller i → (i < s.regs R.free ∨ s.regs R.free + src.length ≤ i) →
    f.mem i = s.mem i

/-- No successful reply, address mapping, or file register initialization
is supplied. The `Page` index used to apply the ingress lemma is immaterial
for a sibling, as shown by `Input.ingress` for *every* page. -/
theorem read (h : Input s name dir fs)
    (call : ReadCall (observations e.env) e.path (sibling dir name)
      (data (cursor fs) name) (limit (cursor fs) name))
    (honest : e.Honest world)
    (fits : HostedFile.Ingress.Fits (e.packet (sibling dir name)) (limit (cursor fs) name))
    (got : source (observations e.env) (sibling dir name) (data (cursor fs) name)
      (limit (cursor fs) name) = some src) (regs : Fin 21 → Nat) (wr : WriteReplies) :
    ∃ f es, Receipt s e name dir fs world src regs wr f es := by
  let g : Page := ⟨HostPort.Pack.identity,0,(e.packet (sibling dir name)).x.x,0⟩
  have req := h.ingress call g
  obtain ⟨f,es,file,post⟩ := HostedFile.input_run ⟨regs,before s.mem⟩
    (HostedFile.Ingress.canonical (e.packet (sibling dir name))) wr req.accepted req.reading
  have result := (fits.packets call honest).result call honest req post
  obtain ⟨out,more,clean⟩ := source_out got
  have pass := result.pass_iff.mpr (by rw [out]; rfl)
  have actual : f.mem 50006 = src.length := by rw [result.actual,out]; rfl
  obtain ⟨report,frame⟩ := returned post req.accepted req.reading req.width pass actual
  obtain ⟨lo,hi,space,cap⟩ := call.bounds
  have size := ((ProofInbox.source_iff lo hi space cap).mp got).2
  refine ⟨f,es,h,call,handoff s f.mem,file,post,result,out,report,?_,more,clean,size,?_⟩
  · rw [h.free,← (result.data out).1]; exact ProofDriver.read_at
  · intro i caller away
    apply Eq.trans _ (before_frame s.mem i caller)
    apply frame i caller
    rw [h.free,← req.data] at away
    exact away

theorem Receipt.bounds (r : Receipt s e name dir fs world src regs wr f es) :
    src.length ≤ s.regs R.left ∧ s.regs R.free + src.length + 1 < 2497152 := by
  have size := r.size
  have hi := r.input.high
  rw [r.input.free,r.input.left]
  unfold limit at size; omega

/-- The upper caller interval starts at 14000000, well before the serial
window [17825792, 17825792+786432). No subrange is private to slot 20. -/
theorem serialCaller {i : Nat} (hi : 14000000 ≤ i) : HostedFile.Caller i :=
  ⟨.inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega),.inr hi⟩

theorem Receipt.serial (r : Receipt s e name dir fs world src regs wr f es)
    (i : Nat) (hi : 14000000 ≤ i) : f.mem i = s.mem i ∧ ∀ ev ∈ es, ev.before i = s.mem i := by
  have caller := serialCaller hi
  have room := r.bounds.2
  exact ⟨r.readFrame i caller (.inr (by omega)),fun ev mem =>
    (r.post.before i caller ev mem).trans (before_frame _ i caller)⟩

end FormLang.Stage2.HostedCompile.SiblingFile
