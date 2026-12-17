import FormLang.Stage2.HostedCompileSibling

/-!
# A whole reached batch, in resolver order

The induction maintains the original batch and its consumed prefix.
Thus each call has the correct cursor-dependent limit. The final branch
is derived from the remaining wire length, including every NUL.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}
open ProofGate (From)
open ProofSource (Plan Planned)
open ProofImports (Resolved)
variable {p : Plan}
open ProofInbox (Directory sibling data limit guards readNext)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
variable {page : Page} {wr : WriteReplies} {ev : Event} {d n : Nat}

variable {name : Cells} {f : HostedFile.St} {regs0 : Fin 21 → Nat}
  {before after prior : List File}

structure Site (e : Inputs) (r : Root) (files : List File) (name src : Cells) : Prop where
  fit : ProofInbox.Fits files
  guard : guards r.dir (cursor files) name = true
  call : ReadCall (observations e.env) e.path (sibling r.dir name)
    (data (cursor files) name) (limit (cursor files) name)
  got : ProofInbox.source (observations e.env) (sibling r.dir name) (data (cursor files) name)
    (limit (cursor files) name) = some src

theorem locate (prior : ReadRounds (observations e.env) e.path r files)
    (b : Batch (observations e.env) r.dir files (before ++ (name,src) :: after)) :
    Site e r (files ++ before) name src := by
  have fits : ProofInbox.Fits (files ++ before) := by
    apply ProofInbox.Fits.prefix (more := (name,src) :: after)
    rw [List.append_assoc]
    exact b.fits
  have head : (stems before).foldlM (readNext (observations e.env) r.dir) (cursor files) =
      some (cursor (files ++ before)) :=
    (ProofInbox.fill_iff fits.prefix).mpr ⟨before,rfl,
      fun f hit => b.allowed f (List.mem_append_left _ hit),fits,rfl⟩
  have field := b.position
  obtain ⟨_,_,_,_,next,_,size,_⟩ := field
  have guard : guards r.dir (cursor (files ++ before)) name = true := by
    cases check : guards r.dir (cursor (files ++ before)) name with
    | true => rfl
    | false => simp [readNext,check] at next
  have hi := (ProofInbox.guards_iff.mp guard).2.2.2
  have lo : 400000 ≤ data (cursor (files ++ before)) name := by simp only [data,cursor]; omega
  have ask := b.requested
  have width := b.width
  simp only [stems,List.map_append,List.map_cons] at ask width
  refine ⟨fits,guard,.next prior ask width head guard,?_⟩
  have srcOk := b.allowed (name,src) (List.mem_append_right _ (.head _))
  apply (ProofInbox.source_iff (by omega) (by omega) (by unfold limit; omega) (by unfold limit; omega)).mpr
  exact ⟨srcOk.observed,size⟩

def resume : List File → Code
  | [] => B.resolve
  | _::_ => B.request

theorem Queue.branch (h : Queue t e.path r files more) :
    (if t.regs R.start < t.regs R.last then B.request else B.resolve) = resume more := by
  rw [←h.last]
  cases more with
  | nil => exact ite_eq_right (Nat.lt_irrefl _)
  | cons f fs => exact ite_eq_left (Nat.lt_add_of_pos_right (nonempty (f::fs) (by simp)))

theorem advance (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (site : Site e r files name src) (h : Queue s e.path r files ((name,src)::more)) :
    ∃ t ev, Run B.request s (resume more) t [ev] ∧ Read e world (sibling r.dir name) src ev ∧
      Queue t e.path r (files ++ [(name,src)]) more ∧ Arguments s t := by
  obtain ⟨u,path,prepared⟩ := SiblingName.prepare (h.pre site.fit site.guard)
  have header := h.header prepared site.fit site.guard
  obtain ⟨t,f,es,read⟩ := SiblingFile.mounted u e name r.dir files header site.call mount.honest
    (mount.fits site.call) site.got (fun _ => 0) wr
  have saved := h.next prepared read
  have route := read.compiler
  rw [←read.start,←read.last,saved.branch] at route
  exact ⟨t,_,path.silentThen route,⟨rfl,⟨page,_,_,site.call,header.ingress site.call page,
    read.result,read.outcome⟩,f,es,wr,read.file,read.post,rfl⟩,saved,(h.placed prepared read).2⟩

-- Strengthen `fill` with a command equality. A `Schedule` alone permits
-- additional local calls between the sibling reads.
theorem fillCommands (page : Page) (wr : WriteReplies) (mount : Mounted e world)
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

theorem fill (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (prior : ReadRounds (observations e.env) e.path r files)
    (b : Batch (observations e.env) r.dir files (before ++ more))
    (h : Queue s e.path r (files ++ before) more) :
    ∃ t es, Run (resume more) s B.resolve t es ∧ Schedule seed e world (filesAt r.dir more) es ∧
      Held t e.path r (files ++ before ++ more) ∧ Arguments s t := by
  obtain ⟨_,_,path,order,last,args,_⟩ := fillCommands (seed := seed) page wr mount prior b h
  exact ⟨_,_,path,order,last,args⟩

end Resolve
end FormLang.Stage2.HostedCompile
