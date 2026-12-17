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

variable {d : Deep w 256} {exit : Nat}

/-- For a returning or interrupted *planned* compilation these are all
successful source reads. This uses the actual schedule, not the command
number: a failed read also uses command 20. -/
def Sources (e : Inputs) (world : Directory) (es : List Event) :=
  ∀ ev ∈ es, ev.command = 20 → ∃ q src, Resolve.Read e world q src ev

theorem Resolve.Schedule.sources {jobs} (h : Schedule seed e world jobs es) : Sources e world es := by
  induction h with
  | nil => intro _ hit; cases hit
  | silent a _ ih =>
    intro ev hit cmd
    rcases List.mem_cons.mp hit with rfl | hit
    · cases a with
      | reset r => have := r.command; omega
      | guest lo hi => omega
    exact ih _ hit cmd
  | file a _ ih =>
    intro ev hit cmd
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_,_,a⟩
    exact ih _ hit cmd

theorem Sources.extend (h : Sources e world es) (silent : ∀ ev ∈ fs, ev.command ≠ 20) :
    Sources e world (es ++ fs) := by
  intro ev hit cmd
  rcases List.mem_append.mp hit with left | right
  · exact h _ left cmd
  exact (silent _ right cmd).elim

theorem Locals.no_file (calls : Locals seed es) : ∀ ev ∈ es, ev.command ≠ 20 := by
  intro ev hit
  cases calls _ hit with
  | reset r => have := r.command; omega
  | guest lo hi => omega

theorem Built.no_file (h : Built seed files p s t es snap file) : ∀ ev ∈ es, ev.command ≠ 20 := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := h.chain
  refine List.forall_mem_append.mpr ⟨c.calls.no_file,?_⟩
  cases tail with
  | scalar => simp
  | vector call => simp [call.command]

theorem Finished.sources (h : Finished seed fuel e world r files p s z es) : Sources e world es := by
  cases h with
  | stopped front stop => exact front.calls.sources.extend stop.calls.no_file
  | judged t =>
    obtain ⟨_,_,_,front,⟨_,built,_⟩,split⟩ := t.chain
    rw [split]
    exact (front.calls.sources.extend built.no_file).extend (by simp [t.last])

theorem PendingAudit.sources (h : PendingAudit seed fuel e world r files p s z es) :
    Sources e world es := by
  obtain ⟨_,_,_,_,_,front,post,rfl⟩ := h.chain
  obtain ⟨_,built,_⟩ := post.chain
  exact front.calls.sources.extend built.no_file

variable {q : Path}

/-- The raw pathname is determined by the *physical* request even when
its descriptor, size or contents were rejected. -/
theorem Execution.read_only (h : Execution seed w fuel e world ev ip x exit y) (cmd : ev.command = 20)
    (name : HostPath.request ev.before = some (HostPath.parts q)) :
    exit = 0x348 ∧ ev.before 50000 ≤ 2 ∧ ∃ wr f packets,
      FileRun seed d ev ip x y (HostedFile.Ingress.canonical (e.packet q)) wr f packets := by
  have eq {q' : Path} (a : HostPath.request ev.before = some (HostPath.parts q')) : q' = q := by
    have raw (p : Path) : (HostPath.parts p).raw = p := (HostPath.parts_exact.mp rfl).1
    simpa only [raw] using congrArg HostPath.Parts.raw (Option.some.inj (a.symm.trans name))
  cases h with
  | fresh call =>
    cases call with
    | reset r => have := r.command; omega
    | guest lo hi => omega
  | read matched run | bad matched run =>
    obtain ⟨_,_,_,_,request,_⟩ := matched.request
    cases eq request.accepted
    exact ⟨rfl,request.reading,_,_,_,run⟩
  | malformed bad => rw [bad.rejected] at name; contradiction
  | vector call => have := call.command; omega
  | proof eq => omega

theorem file_call {stop : Nat} (run : thread seed w fuel e world [] start a stop b (es ++ ev :: fs))
    (cmd : ev.command = 20) (name : HostPath.request ev.before = some (HostPath.parts q))
    (d : Deep w 256) :
    ∃ ip caller u v post wr f packets,
      thread seed w fuel e world [] start a (ip+31) caller es ∧
      Action seed w (fun _ => Service seed fuel e world) es ev ip caller u 0x348 v post ∧
      FileRun seed d ev ip u v (HostedFile.Ingress.canonical (e.packet q)) wr f packets ∧
      thread seed w fuel e world (es ++ [ev]) (ip+40) post stop b fs ∧ ev.before 50000 ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := run.at_event
  obtain ⟨rfl,reading,_,_,_,call⟩ := Execution.read_only (d := d) body cmd name
  exact ⟨_,_,_,_,_,_,_,_,before,act,call,after,reading⟩

/-- The observed bytes are supplied by *this* nested file run on the
shared host window. No unframed continuation or read is assumed. -/
theorem file_at {stop : Nat} (run : thread seed w fuel e world [] start a stop b (es ++ ev :: fs))
    (success : Sources e world (es ++ ev :: fs)) (cmd : ev.command = 20) (d : Deep w 256) :
    ∃ q src ip caller u v post wr f packets,
      thread seed w fuel e world [] start a (ip+31) caller es ∧
      Action seed w (fun _ => Service seed fuel e world) es ev ip caller u 0x348 v post ∧
      FileRun seed d ev ip u v (HostedFile.Ingress.canonical (e.packet q)) wr f packets ∧
      thread seed w fuel e world (es ++ [ev]) (ip+40) post stop b fs ∧
      ev.before 50000 ≤ 2 ∧ fetch ev = some (q,src) ∧
      world q = some (e.packet q).body ∧ src = Artifact.codes (e.packet q).body := by
  obtain ⟨q,src,matched⟩ := success ev (List.mem_append_right _ (.head _)) cmd
  obtain ⟨_,_,_,_,req,_⟩ := matched.request
  obtain ⟨_,_,_,_,_,_,_,_,before,act,call,after,reading⟩ := file_call run cmd req.accepted d
  exact ⟨q,src,_,_,_,_,_,_,_,_,before,act,call,after,reading,matched.fetch_eq,
    matched.exact.1,matched.exact.2.1⟩

end FormLang.Stage2.HostedCompile
