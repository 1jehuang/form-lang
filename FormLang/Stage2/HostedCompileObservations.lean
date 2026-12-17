import FormLang.Stage2.HostedCompileOutcome

/-!
# The file operations observed on a complete compiler path

Decode pathname and data words from the actual before/after snapshots,
not the launcher's planned inputs. Their ordered list is exactly the root
followed by the resolved imports. The inverse theorem covers every file
command, including duplicate addresses or repeated command numbers.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify address imageBase)
open HostPort (Window Stack Deep Request Realized)
open HostPort.Nested (Isolated)
open HostPort.CheckedIO (Endpoint)
open ProofGate

variable {seed : Bytes} {ev : Event} {w : Window} {ip start : Nat} {x a b y : State}
  {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event}

open ProofSource (Plan)
open ProofInbox (Path Root Directory)
open ProofInbox.Metadata (Inputs)
open Resolve (Frontend Schedule Mounted Initial Arguments)
open HostPort (Provides Action Fits Replies Command)
open ProofDriver.Budget (ports)

variable {e : Inputs} {world : Directory} {files : Files} {p : Plan} {r : Root} {src : List Nat}
  {file : Bytes} {snap : TermQuote.Snapshot} {s t u z : St} {fs gs : List Event} {fuel : Nat}

open Resolve (Fetch)

/-- Observe a file call through the stored request and returned count. -/
def fetch (ev : Event) : Option Fetch :=
  if ev.command = 20 then (HostPath.request ev.before).map fun path =>
    (path.raw,ProofDriver.read ev.after (ev.before 50002) (ev.after 50006))
  else none

theorem Local.silent (h : Local seed ev) : fetch ev = none := by
  have no : ev.command ≠ 20 := by
    cases h with
    | reset r => have := r.command; omega
    | guest lo hi => omega
  exact ite_eq_right no

theorem Resolve.Read.fetch_eq {q : Path} (h : Resolve.Read e world q src ev) :
    fetch ev = some (q,src) := by
  obtain ⟨_,_,_,_,request,_⟩ := h.request
  obtain ⟨_,_,_,len,data⟩ := h.exact
  have raw : (HostPath.parts q).raw = q := (HostPath.parts_exact.mp rfl).1
  rw [fetch,ite_eq_left h.command,request.accepted,Option.map_some,raw,len,ProofDriver.read_eq data]

theorem Resolve.Schedule.observed {jobs} (schedule : Schedule seed e world jobs es) :
    es.filterMap fetch = jobs := by
  induction schedule with
  | nil => rfl
  | silent h _ ih => simp only [List.filterMap_cons,h.silent,ih]
  | file h _ ih => simp only [List.filterMap_cons,h.fetch_eq,ih]

theorem Locals.silent (calls : Locals seed es) : es.filterMap fetch = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filterMap_cons,(calls _ (.head _)).silent,ih (fun _ hit => calls _ (.tail _ hit))]

theorem Built.silent (h : Built seed files p s t es snap file) : es.filterMap fetch = [] := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := h.chain
  rw [List.filterMap_append,c.calls.silent,List.nil_append]
  cases tail with
  | scalar => rfl
  | vector call => simp [fetch,call.command]

theorem Finished.observations (h : Finished seed fuel e world r files p s z es) :
    es.filterMap fetch = Resolve.names e.path r.dir files := by
  cases h with
  | stopped front stop => rw [List.filterMap_append,front.calls.observed,stop.calls.silent,List.append_nil]
  | judged t =>
    obtain ⟨_,_,_,front,⟨_,built,_⟩,split⟩ := t.chain
    have proof := t.last
    rw [split,List.filterMap_append,List.filterMap_append,front.calls.observed,built.silent]
    simp [fetch,proof]

variable {d : Deep w 256} {exit : Nat} {q : Path} {last : State}

theorem Execution.read_only (h : Execution seed w fuel e world ev ip x exit y) (cmd : ev.command = 20) :
    exit = 0x348 ∧ ∃ q src wr f packets, Resolve.Read e world q src ev ∧
      FileRun seed d ev ip x y (HostedFile.Ingress.canonical (e.packet q)) wr f packets := by
  cases h with
  | fresh call =>
    cases call with
    | reset r => have := r.command; omega
    | guest lo hi => omega
  | read matched run => exact ⟨rfl,_,_,_,_,_,matched,run⟩
  | vector call => have := call.command; omega
  | proof eq => omega

/-- The observed bytes are supplied by *this* nested file run on the
shared host window. No unframed continuation or read is assumed. -/
theorem file_at (run : thread seed w fuel e world [] start a returnIP b (es ++ ev :: fs))
    (cmd : ev.command = 20) (d : Deep w 256) :
    ∃ q src ip caller u v post wr f packets,
      thread seed w fuel e world [] start a (ip+31) caller es ∧
      Action seed w (fun _ => Service seed fuel e world) es ev ip caller u 0x348 v post ∧
      FileRun seed d ev ip u v (HostedFile.Ingress.canonical (e.packet q)) wr f packets ∧
      thread seed w fuel e world (es ++ [ev]) (ip+40) post returnIP b fs ∧
      ev.before 50000 ≤ 2 ∧ fetch ev = some (q,src) ∧
      world q = some (e.packet q).body ∧ src = Artifact.codes (e.packet q).body := by
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := run.at_event
  obtain ⟨rfl,q,src,_,_,_,matched,call⟩ := Execution.read_only (d := d) body cmd
  obtain ⟨_,_,_,_,req,_⟩ := matched.request
  exact ⟨q,src,_,_,_,_,_,_,_,_,before,act,call,after,req.reading,matched.fetch_eq,
    matched.exact.1,matched.exact.2.1⟩

end FormLang.Stage2.HostedCompile
