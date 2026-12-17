import FormLang.Stage2.HostedCompileBatch

/-!
# Repeated resolution on the ordinary compiler path

The compiler and the inbox have the same sequence of acquired files.
Every retry makes a fresh snapshot and a fresh native call. The proof
does not postulate a per-call trace, a successful guest or a borrow of
the final snapshot at an earlier cursor.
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

open ProofInbox (Observations First)
open Artifact (codes)

/-- The command projection up to, but not including, the next resolver call.
Each retry is followed by exactly one slot 20 call per requested sibling. -/
inductive RoundCommands (obs : Observations) (q : Path) (r : Root) :
    List File → List Nat → Prop where
  | first {src : Cells} : First obs q r src → RoundCommands obs q r [(codes r.stem,src)] [20]
  | retry {files more : List File} {cmds : List Nat} : RoundCommands obs q r files cmds → Batch obs r.dir files more →
      RoundCommands obs q r (files ++ more) (cmds ++ ([1,9] ++ List.replicate more.length 20))

private theorem snapshot (rounds : ReadRounds obs q r files) : Snapshot true files := by
  cases rounds with
  | first first => exact first.snapshot
  | retry _ batch => exact batch.snapshot

structure Completed (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (files final : List File) (s t : St) (es : List Event) (imp root : Cells) : Prop where
  path : Run B.resolve s B.resolved t es
  order : ∃ more, final = files ++ more ∧ Schedule seed e world (filesAt r.dir more) es
  ready : Closed t imp root
  args : Arguments s t
  commands : ∀ cmds, RoundCommands (observations e.env) e.path r files cmds →
    ∃ last, RoundCommands (observations e.env) e.path r final last ∧
      cmds ++ es.map HostPort.Event.command = last ++ [1,9]

theorem complete (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (history : ReadRounds (observations e.env) e.path r files)
    (todo : ProofInbox.Trace (observations e.env) r.dir files result)
    (successful : result = some final) (res : Resolved true final imp root)
    (h : Held s e.path r files) : ∃ t es, Completed seed e world r files final s t es imp root := by
  induction todo generalizing s with
  | reject => cases successful
  | done _ =>
    cases successful
    obtain ⟨t,es,call⟩ := attempt ok h (snapshot history)
    obtain ⟨path,closed⟩ := call.accept res
    have clients : Schedule seed e world [] es := by
      simpa using (Schedule.prepend (e := e) (world := world) call.localCalls .nil)
    exact ⟨t,es,path,⟨[],(List.append_nil _).symm,clients⟩,closed,call.args,
      fun cmds rounds => ⟨cmds,rounds,by rw [call.commands]⟩⟩
  | @retry files added out b _ ih =>
    obtain ⟨t,es,call⟩ := attempt ok h (snapshot history)
    obtain ⟨ask,queue⟩ := call.ask b
    obtain ⟨u,fs,filled,calls,held,args,cmds⟩ := fillCommands (seed := seed) page wr mount history
      (before := []) (more := added) b (by simpa using queue)
    have start : resume added = B.request := by
      have ne := b.fresh.1
      cases added with
      | nil => exact (ne rfl).elim
      | cons => rfl
    rw [start] at filled
    rw [List.append_nil] at held
    obtain ⟨z,gs,last⟩ := ih (.retry history b) successful held
    obtain ⟨suffix,eq,sched⟩ := last.order
    refine ⟨z,_,ask.trans (filled.trans last.path),⟨added ++ suffix,by rwa [←List.append_assoc],?_⟩,
      last.ready,call.args.trans (args.trans last.args),?_⟩
    · rw [filesAt,List.map_append]
      exact .prepend call.localCalls (calls.append sched)
    intro ns rounds
    obtain ⟨out,steps,eq⟩ := last.commands _ (.retry rounds b)
    refine ⟨out,steps,?_⟩
    rw [List.map_append,List.map_append,call.commands,cmds,←eq]
    simp only [List.append_assoc]

/-- Name and body of the root, then all siblings in their acquired order. -/
def names (path dir : Path) : List File → List Fetch
  | [] => []
  | f::fs => (path,f.2) :: filesAt dir fs

structure Acquired (seed : Bytes) (e : Inputs) (world : Directory) (r : Root)
    (files : List File) (s t : St) (es : List Event) (imp root : Cells) : Prop where
  path : Run B.entry s B.resolved t es
  calls : Schedule seed e world (names e.path r.dir files) es
  resolved : Resolved true files imp root
  ready : Closed t imp root
  args : Arguments s t
  commands : ∃ prior, RoundCommands (observations e.env) e.path r files prior ∧
    es.map HostPort.Event.command = prior ++ [1,9]

theorem acquire (ok : LinuxSeed.verify seed = true) (page : Page) (wr : WriteReplies)
    (mount : Mounted e world) (initial : Initial e r s)
    (loaded : ProofInbox.load (observations e.env) e.path = some files)
    (res : Resolved true files imp root) : ∃ t es, Acquired seed e world r files s t es imp root := by
  obtain ⟨a,src,first,rest⟩ := ProofInbox.load_iff.mp loaded
  have eq : a = r := Option.some.inj ((ProofInbox.rootName_iff.mpr first.valid).symm.trans
    (ProofInbox.rootName_iff.mpr initial.valid))
  subst a
  obtain ⟨u,ev,entry⟩ := rootRead page wr mount initial first
  obtain ⟨t,es,done⟩ := complete ok page wr mount (.first first) rest rfl res entry.toHeld
  obtain ⟨tail,order,calls⟩ := done.order
  refine ⟨_,_,entry.path.trans done.path,?_,res,done.ready,entry.args.trans done.args,?_⟩
  · rw [order]
    exact .file entry.read calls
  rw [List.map_append,List.map_singleton,entry.read.command]
  exact done.commands _ (.first first)

end Resolve
end FormLang.Stage2.HostedCompile
