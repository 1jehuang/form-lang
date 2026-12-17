import FormLang.Stage2.HostedCompileRounds

/-!
# Complete ordinary mounted compiler front end

Only an independently loaded and planned program, the mounted OS and
argument ABI, and a verified image are required. In particular the caller
is not given a successful file return, a filled import arena, a module
response, a guest safety proof or a budget for a proof checker.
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
variable {final : List File} {result : Option (List File)} {z : St}
variable {snap : TermQuote.Snapshot} {fuel : Nat} {file : Bytes} {gs : List Event}

structure Frontend (seed : Bytes) (e : Inputs) (world : Directory) (r : Root) (files : List File)
    (p : Plan) (s t : St) (es : List Event) : Prop where
  loaded : ProofInbox.load (observations e.env) e.path = some files
  source : From true files p
  path : Run B.entry s B.after_242 t es
  calls : Schedule seed e world (names e.path r.dir files) es
  ready : ModuleReady p t
  args : Arguments s t
  cut : ∃ u pre mid, es = pre ++ mid ∧
    Acquired seed e world r files s u pre p.source.sections.1 p.source.sections.2 ∧
    Normalized seed p u t mid

theorem frontend (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (initial : Initial e r s)
    (loaded : ProofInbox.load (observations e.env) e.path = some files) (src : From true files p) :
    ∃ t es, Frontend seed e world r files p s t es := by
  obtain ⟨resolved,plan⟩ := src
  obtain ⟨u,pre,acq⟩ := acquire ok page wr mount initial loaded resolved
  obtain ⟨t,fs,split⟩ := normalized ok acq.ready resolved plan
  have silent : Schedule seed e world [] fs := by
    simpa using (Schedule.prepend (e := e) (world := world) split.localCalls .nil)
  refine ⟨_,_,loaded,.intro resolved plan,acq.path.trans split.path,
    by simpa using acq.calls.append silent,split.ready,acq.args.trans split.args,
    u,pre,fs,rfl,?_,split⟩
  rw [plan.parsed.exact]; exact acq

namespace Frontend
variable (h : Frontend seed e world r files p s t es)
include h

theorem fits (fit : HostPort.Fits s) : HostPort.Fits t := h.path.fits fit h.calls.replies

theorem contents : ∀ fetch ∈ names e.path r.dir files,
    ∃ raw, world fetch.1 = some raw ∧ fetch.2 = Artifact.codes raw := h.calls.contents

/-- The job decoder sees the physical byte count, job count and actual
slot 16 response, not the model's re-encoding in isolation. -/
theorem jobs : t.mem 17301502 = 0 ∧ ProofJobs.decode true (t.mem 17301501)
    (read t.mem 17825792 (t.mem 17301503)) = some p.emit := by
  have size : t.mem 17301503 = p.emit.bytes.length := h.ready.size
  have count : t.mem 17301501 = p.n := h.ready.count
  have data : At t.mem 17825792 p.emit.bytes := h.ready.bytes
  rw [size,count,read_eq data]
  exact ⟨h.ready.status,(ModuleGuest.planned h.source).wire.mpr rfl⟩

end Frontend

end Resolve
end FormLang.Stage2.HostedCompile
