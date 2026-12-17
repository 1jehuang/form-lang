import FormLang.Stage2.HostedCompileModule
import FormLang.Stage2.HostedCompileSiblingFile
import FormLang.Stage2.HostedCompileEntryTrace

/-!
# Ordered file calls of the compiler

A list of path/content pairs indexes the service trace. Only a real
slot 20 invocation can advance the index. Resets and fetched source
computations are silent at this level. There is no freedom to skip a
requested name, use a cached response, or append additional file calls.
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
open ProofInbox (Directory sibling data limit source)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
variable {page : Page} {wr : WriteReplies} {ev : Event} {d n : Nat}

/-- Only packets actually requested by this mount require finite-word
representations. In particular, this is not a successful-read oracle. -/
structure Mounted (e : Inputs) (world : Directory) : Prop where
  honest : e.Honest world
  fits : ∀ ⦃q d n⦄, ReadCall (observations e.env) e.path q d n →
    HostedFile.Ingress.Fits (e.packet q) n

abbrev filesAt (dir : Path) (files : List File) :=
  files.map (fun f => (sibling dir f.1,f.2))

def beginFile (ev : Event) : HostedFile.St := ⟨fun _ => 0,ev.before⟩

/-- One file caller and its full, matching nested callee. -/
structure Read (e : Inputs) (world : Directory) (q : Path) (src : Cells) (ev : Event) : Prop where
  command : ev.command = 20
  request : ∃ (g : Page) (d n : Nat), ReadCall (observations e.env) e.path q d n ∧
    HostedFile.Ingress.Request g e q d n ev.before ∧
    HostedFile.Ingress.Result e world q d n ev.after ∧ HostedFile.Ingress.out e q d n = some src
  nested : ∃ (t : HostedFile.St) (es : List Event) (wr : WriteReplies),
    HostedFile.Run HostedFile.B.entry (beginFile ev) HostedFile.B.halt t es ∧
    HostedFile.Post ev.before (HostedFile.Ingress.canonical (e.packet q)) wr t es ∧ ev.after = t.mem

theorem Read.bound (h : Read e world q src ev) (fit : HostPort.Bounded ev.before) :
    HostPort.Bounded ev.after := by
  obtain ⟨_,_,_,path,post,finish⟩ := h.nested
  rw [finish]
  exact (path.fits ⟨fun _ => show 0 < 2^64 by decide,fit⟩ post.returned.replies).mem

theorem Read.exact (h : Read e world q src ev) :
    world q = some (e.packet q).body ∧ src = Artifact.codes (e.packet q).body ∧
    ev.after 50005 = 1 ∧ ev.after 50006 = src.length ∧
    At ev.after (ev.before 50002) src := by
  obtain ⟨g,d,n,_,req,res,yes⟩ := h.request
  obtain ⟨bytes,words,mount⟩ := res.data yes
  refine ⟨mount,words,by rw [res.pass,yes]; rfl,by rw [res.actual,yes]; rfl,?_⟩
  rw [req.data]
  exact bytes ▸ (read_at (m := ev.after) (addr := d) (len := src.length))

abbrev Fetch := Path × Cells

inductive Schedule (seed : Bytes) (e : Inputs) (world : Directory) : List Fetch → List Event → Prop where
  | nil : Schedule seed e world [] []
  | silent {jobs ev es} : Local seed ev → Schedule seed e world jobs es →
      Schedule seed e world jobs (ev :: es)
  | file {q src jobs ev es} : Read e world q src ev → Schedule seed e world jobs es →
      Schedule seed e world ((q,src) :: jobs) (ev :: es)

namespace Schedule
variable {jobs next : List Fetch}

theorem append (a : Schedule seed e world jobs es) (b : Schedule seed e world next fs) :
    Schedule seed e world (jobs ++ next) (es ++ fs) := by
  induction a with
  | nil => exact b
  | silent h _ ih => exact .silent h ih
  | file h _ ih => exact .file h ih

theorem prepend (calls : Locals seed es) (b : Schedule seed e world jobs fs) :
    Schedule seed e world jobs (es ++ fs) := by
  induction es with
  | nil => exact b
  | cons x xs ih => exact .silent (calls _ (.head _)) (ih fun a h => calls a (.tail _ h))

theorem replies (h : Schedule seed e world jobs es) : HostPort.Replies es := by
  induction h with
  | nil => intro _ hit; cases hit
  | silent ok _ ih => exact List.forall_mem_cons.mpr ⟨ok.bounded,ih⟩
  | file ok _ ih => exact List.forall_mem_cons.mpr ⟨ok.bound,ih⟩

theorem contents (h : Schedule seed e world jobs es) :
    ∀ p ∈ jobs, ∃ raw, world p.1 = some raw ∧ p.2 = Artifact.codes raw := by
  induction h with
  | nil => intro _ hit; cases hit
  | silent _ _ ih => exact ih
  | file ok _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,ok.exact.1,ok.exact.2.1⟩,ih⟩

end Schedule

end Resolve
end FormLang.Stage2.HostedCompile
