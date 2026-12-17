import FormLang.Stage2.HostedCompileRootFailureRead
import FormLang.Stage2.HostedCompileSibling
import FormLang.Stage2.HostedCompileSiblingFailureCheck

/-! A failed sibling uses the same name preparation, slot-20 handoff and
mounted input contract as a successful one. Neither the unused source
component of the current queue field nor any later field is inspected. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Directory Path Root Fits guards cursor sibling data limit observations ReadCall)
open ProofInbox.Metadata (Inputs)
open ProofImports (File)
open ProofJobs (Cells)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)

variable {e : Inputs} {world : Directory} {q : Path} {r : Root} {files more : List File}
  {s u t : St} {ev : Event} {name unused : Cells}

structure FailedSite (e : Inputs) (r : Root) (files : List File) (name : Cells) : Prop where
  fit : Fits files
  guard : guards r.dir (cursor files) name = true
  call : ReadCall (observations e.env) e.path (sibling r.dir name)
    (data (cursor files) name) (limit (cursor files) name)
  failed : ProofInbox.source (observations e.env) (sibling r.dir name)
    (data (cursor files) name) (limit (cursor files) name) = none

/-- Only word 75 differs from the RAM returned by the last mounted file
invocation. In particular the status here is not a model-side choice. -/
structure SiblingHalt (e : Inputs) (world : Directory) (q : Path) (s t : St) (ev : Event) : Prop where
  last : BadRead e world q ev
  args : Arguments s t
  memory : t.mem = Isa.upd ev.after 75 (if ev.after 50005 = 1 then 22 else 27)

namespace SiblingHalt

theorem prepend (h : SiblingHalt e world q u t ev) (args : Arguments s u) :
    SiblingHalt e world q s t ev := ⟨h.last,args.trans h.args,h.memory⟩

theorem diag (h : SiblingHalt e world q s t ev) :
    t.mem 75 = if ev.after 50005 = 1 then 22 else 27 := by rw [h.memory]; rfl

theorem status (h : SiblingHalt e world q s t ev) : t.mem 75 = 22 ∨ t.mem 75 = 27 := by
  rw [h.diag]; split <;> simp

theorem reason (h : SiblingHalt e world q s t ev) :
    (t.mem 75 = 27 ∧ ev.after 50005 = 0) ∨
    (t.mem 75 = 22 ∧ ev.after 50005 = 1 ∧ (ev.after 50006 = 0 ∨
      0 ∈ HostPath.cells ev.after (ev.before 50002) (ev.after 50006))) := by
  obtain ⟨_,_,_,_,req,result,bad⟩ := h.last.request
  rw [h.diag,req.data]
  by_cases pass : ev.after 50005 = 1
  · rw [result.source,ite_eq_left pass] at bad
    refine .inr ⟨ite_eq_left pass,pass,?_⟩
    split at bad <;> first | assumption | contradiction
  · refine .inl ⟨ite_eq_right pass,?_⟩
    rw [result.pass] at pass ⊢
    split at pass <;> first | contradiction | exact ite_eq_right (by assumption)

end SiblingHalt

private theorem preserved (prepared : SiblingName.Prepared s u r files name)
    {rd : HostedFile.ReadReplies} {wr : WriteReplies} {f : HostedFile.St} {es : List Event}
    (post : HostedFile.Post (SiblingFile.before u.mem) rd wr f es) {code : Nat}
    (mem : t.mem = Isa.upd f.mem 75 code) : Arguments s t := by
  intro i cell
  unfold DriverWord at cell
  have caller : HostedFile.Caller i := by constructor <;> omega
  have low : 400000 ≤ (cursor files).free := Nat.le_add_right _ _
  have below : i < SiblingFile.before u.mem 50002 := by
    change i < u.mem 50002
    rw [prepared.dest,data]; omega
  rw [mem,Isa.upd,ite_eq_right (show i ≠ 75 by omega),post.frame i caller (.inr (.inr (.inl below))),
    SiblingFile.before_frame u.mem i caller]
  exact prepared.frame i (by omega) (by omega) (by omega) (.inl (by omega))

/-- Start at the real request cursor with an arbitrary remaining wire.
The event's before RAM comes from the prepared state, and its after RAM
is shared by the file postcondition and the compiler's rejection path. -/
theorem stopRequest (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (site : FailedSite e r files name) (h : Queue s e.path r files ((name,unused)::more)) :
    ∃ t ev, Run B.request s B.halt t [ev] ∧ SiblingHalt e world (sibling r.dir name) s t ev := by
  obtain ⟨u,path,prepared⟩ := SiblingName.prepare (h.pre site.fit site.guard)
  have header := h.header prepared site.fit site.guard
  have req := header.ingress site.call page
  obtain ⟨f,es,file,post⟩ := HostedFile.input_run ⟨fun _ => 0,SiblingFile.before u.mem⟩
    (HostedFile.Ingress.canonical (e.packet (sibling r.dir name))) wr req.accepted req.reading
  have result := ((mount.fits site.call).packets site.call mount.honest).result
    site.call mount.honest req post
  have last : BadRead e world (sibling r.dir name) (SiblingFile.event u.mem f.mem) :=
    ⟨rfl,⟨page,_,_,site.call,req,result,site.failed⟩,wr,f,es,rfl,file,post,rfl⟩
  have room : u.regs R.free + limit (cursor files) name < 2497152 := by
    have := header.high
    rw [header.free,limit]; omega
  have bad := site.failed
  rw [← header.free] at result bad
  obtain ⟨t,stop,mem⟩ := SiblingFile.reject (s := serve u f.mem) result header.low room bad
  exact ⟨t,_,path.silentThen ((SiblingFile.handoff u f.mem).thenSilent stop),
    last,preserved prepared post mem,mem⟩

end FormLang.Stage2.HostedCompile.Resolve
