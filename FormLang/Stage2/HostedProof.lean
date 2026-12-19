import FormLang.Stage2.HostedProofSource
import FormLang.Stage2.HostedProofEntry
import FormLang.Stage2.HostedProofLayout
import FormLang.Stage2.HostedProofJob
import FormLang.Stage2.HostedProofReport

/-! Execute the source of slot 21 on the actual prepared job buffer.
Every reached host operation is checked by `Run`. Its dialogue records
reset and dispatch RAMs and optional prints in chronological order. This
is a returning-port path, not a proof of guest termination, service
implementation or parser/checker correctness. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {a n : Nat} {j : Job} {js : List Job} {f : Fault}

private theorem position_cons (ne : js ≠ []) :
    position a (j :: js) f = position (nextAt a j) js f := by
  have split : wire (j :: js.dropLast) = wire [j] ++ wire js.dropLast := wire_append (xs := [j])
  rw [position,position,List.getLast?_cons_of_ne_nil ne,List.dropLast_cons_of_ne_nil ne,
    split,List.length_append,← Nat.add_assoc,nextAt_eq]

/-- A suffix can report a fault only after visiting a job. This avoids
attributing its diagnostic to the preceding successful job. -/
private theorem status_cons (call : Job → Option Fault) :
    status a ((process call n js).cons j) = status (nextAt a j) (process call n js) := by
  have visited (err : (process call n js).fault ≠ none) : (process call n js).seen ≠ [] := by
    cases js with
    | nil => exact (err rfl).elim
    | cons k ks => rw [process]; split <;> exact List.cons_ne_nil _ _
  cases eq : (process call n js).fault with
  | none => simp only [status,Result.cons,eq]
  | some f =>
    have ne := visited (by simp [eq])
    simp only [status,Result.cons,eq,position_cons ne]

variable {h dirty : RAM} {s : St} {sel expected : Nat} {raw image payload : Cells} {m : Module}

private theorem mark_stream (h : RAM) (io : Ports) (jobs : List Job) {m u : RAM}
    (same : SameResults m u) :
    SameResults (jobs.foldl (Guards.mark h io) m) (jobs.foldl (Guards.mark h io) u) := by
  induction jobs generalizing m u with
  | nil => exact same
  | cons j js ih => exact ih (Guards.mark_frame h io j same)

/-- A successful job advances both counters and may issue prints. Only in
this case is the induction hypothesis used. A failure stops at the first
rejected job, without assuming anything about later replies. -/
theorem Stream.execute (src : Stream h a n js) (io : Ports) (pre : Next h a n s) :
    ∃ t es, Run B.next_job s B.halt t es ∧ Preserved h t.mem ∧
      t.regs R.checked = (process (attempt h io) n js).total ∧
      At t.mem 12005 (status a (process (attempt h io) n js)) ∧
      Ordered h io a (process (attempt h io) n js).seen es ∧
      ((process (attempt h io) n js).fault = none →
        SameResults ((process (attempt h io) n js).seen.foldl (Guards.mark h io) s.mem) t.mem) := by
  induction js generalizing a n s with
  | nil =>
    have atEnd : a = h 12001 := src.span
    have all : n = h 12004 := src.total
    rw [atEnd,all] at pre
    obtain ⟨t,path,same,checked,words,results⟩ := Finish.stop pre
    exact ⟨t,[],path,same,checked.trans all.symm,words,.nil,fun _ => results⟩
  | cons j js ih =>
    obtain ⟨ctx,tail⟩ := src.cut
    rcases pre.decide io ctx with ⟨t,es,f,err,path,stop,order⟩ |
      ⟨x,r,p,u,c,ok,first,live,reset,parser,clear,checker,result⟩
    · rw [process,err]
      exact ⟨t,es,path,stop.same,stop.checked,stop.status,order,fun bad => nomatch bad⟩
    · obtain ⟨y,logs,print,reports,next,retained⟩ := Report.accepted ctx live
      obtain ⟨t,es,last,same,checked,words,order,after⟩ := ih tail next
      rw [process,ok]
      refine ⟨t,r :: p :: u :: c :: (logs ++ es),Run.trans first (Run.trans print last),
        same,checked,?_,.cons ctx.valid ok reset parser clear checker reports order,?_⟩
      · change At t.mem 12005 (status a ((process (attempt h io) (n + j.names.length) js).cons j))
        rw [status_cons]; exact words
      · intro ok
        have carry := mark_stream h io (process (attempt h io) (n + j.names.length) js).seen
          (result.trans retained)
        exact carry.trans (after ok)

/-- The checked preparation and decoded module suffice, with arbitrary
initial registers, dirty host scratch and returning guest replies. `B.entry`
is the listing of `source` bound to the verified seed by `verified_code`. -/
theorem execute (setup : prepare dirty sel expected raw image payload = some h)
    (input : Input h m) (io : Ports) (regs : Fin 22 → Nat) :
    ∃ t es, Run B.entry ⟨regs,h⟩ B.halt t es ∧ Executed h io t es := by
  have src := Stream.initial (Layout.prepared setup input) input
  obtain ⟨s,enter,pre,image,results⟩ := Entry.start_clear ⟨regs,h⟩ input.bounded
  have clear : SameResults (fun _ => 0) s.mem := by
    intro i hi
    rcases hi with rfl | ⟨lo,hi⟩
    · exact image
    · exact results i lo hi
  obtain ⟨t,es,path,same,checked,words,order,receipts⟩ := src.execute io pre
  rw [← input.agree] at checked words order receipts
  exact ⟨t,es,Run.silentThen enter path,same,checked,words,order,
    fun ok => (mark_stream h io _ clear).trans (receipts ok)⟩

end FormLang.Stage2.HostedProof
