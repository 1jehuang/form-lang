import FormLang.Stage2.HostPortPrintArgs
import FormLang.Stage2.HostedProofOrder
import FormLang.Stage2.HostedProofHeadingData
import FormLang.Stage2.ProofGate

/-!
# Every reached slot-21 print fits the physical logger

The large-mode job envelope alone allows a heading longer than the logger
limit. Use the resolver snapshot instead: every individual source file is
at most 128 KiB, and the resolver inserts an LF between nonempty files.
Each declaration name is inside one such row. No hypothesis about a
successful job, diagnostic, print, or even the final verdict is needed.
-/
namespace FormLang.Stage2.HostPort.Print
open ProofJobs (Cells Job)
open ProofSource (Plan Decl)
open ProofDriver (RAM Ports wire run)
open HostedProof (Printed Reports Ordered heading)
open LinuxSeed (hostWords)

private theorem chunk {xs : List Cells} {x : Cells} (hit : x ∈ xs) :
    x.length ≤ ([10].intercalate xs).length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => cases List.mem_singleton.mp hit; simp
    | cons z zs =>
      rw [List.intercalate_cons_cons,List.length_append,List.length_append]
      rcases List.mem_cons.mp hit with rfl|tail
      · omega
      have := ih tail
      omega

private theorem line {text row : Cells} (mem : row ∈ text.splitOn 10) : row.length ≤ text.length := by
  have h := chunk mem
  rwa [List.intercalate_splitOn] at h

private theorem separated {xs : List Cells} {row : Cells}
    (cap : ∀ x ∈ xs, x.length ≤ 131072) (hit : row ∈ ([10].intercalate xs).splitOn 10) :
    row.length ≤ 131072 := by
  induction xs with
  | nil => simp at hit; simp [hit]
  | cons x xs ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp cap
    cases xs with
    | nil => rw [List.intercalate_singleton] at hit; exact Nat.le_trans (line hit) head
    | cons y ys =>
      rw [List.intercalate_cons_cons,List.append_assoc,List.cons_append,List.nil_append,
        List.splitOn_append_cons_self] at hit
      rcases List.mem_append.mp hit with first|later
      · exact Nat.le_trans (line first) head
      exact ih more later

private theorem imported {large files imp root} (resolved : ProofImports.Resolved large files imp root)
    {row : Cells} (hit : row ∈ ProofSource.rows imp) : row.length ≤ 131072 := by
  cases resolved with
  | sys => contradiction
  | dfs snap _ _ walk =>
    obtain ⟨order,_,_,_⟩ := walk.ordered trivial (by simp [ProofImports.stems])
    unfold ProofSource.rows at hit
    split at hit
    · contradiction
    apply separated _ hit
    intro x hx
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    have size := (snap.sizes f (order.members.1 (List.mem_reverse.mp mem))).2.2.2
    have := ProofImports.parse_bounds f.2
    omega

private theorem declared {large files} {p : Plan} (src : ProofGate.From large files p)
    {d : Decl} (hit : d ∈ p.source.decls) : d.name.length ≤ 131072 := by
  obtain ⟨resolved,planned⟩ := src
  have parsed := planned.parsed
  have bound : d.line.length ≤ 131072 := by
    rcases List.mem_append.mp hit with up|localRow
    · apply imported resolved
      rw [parsed.dependencies]; exact List.mem_map.mpr ⟨_,up,rfl⟩
    · have member := List.mem_append_right p.source.body
        (List.mem_map.mpr ⟨d,localRow,(rfl : d.line = d.line)⟩ : d.line ∈ p.source.locals.map Decl.line)
      rw [← parsed.partition] at member
      unfold ProofSource.rows at member
      split at member
      · contradiction
      have cap := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parsed.span).1).1).2
      exact Nat.le_trans (line member) cap
  obtain ⟨_,_,_,body,splitName,_⟩ := ProofSource.read_exact (parsed.declared _ hit)
  obtain ⟨_,_,before,after,eq⟩ := ProofSource.name_span splitName
  have pos := congrArg List.length (List.takeWhile_append_dropWhile (p := (!ProofSource.space ·))
    (l := d.line))
  rw [eq] at pos
  simp only [List.length_append,List.length_cons] at pos
  omega

/-- The cap remains 131072 also when the *combined* job budget is 786432. -/
theorem name_cap {large files} {p : Plan} (src : ProofGate.From large files p)
    {j : Job} (job : j ∈ p.emit.jobs) {name : Cells} (hit : name ∈ j.names) : name.length ≤ 131072 := by
  have names : name ∈ p.emit.jobs.flatMap Job.names := List.mem_flatMap.mpr ⟨_,job,hit⟩
  have member : name ∈ p.source.decls.map Decl.name := by
    obtain ⟨_,planned⟩ := src
    exact planned.names.subset names
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
  exact declared src hd

variable {a b : Nat} {data : Cells} {ev : Event} {es : List Event} {h : RAM} {io : Ports}

private theorem same {other : Cells} (first : HostedProof.Print a data ev)
    (second : HostedProof.Print b other ev) (good : Bounds b other) : Bounds a data := by
  have addr := first.addr.symm.trans second.addr
  have len := first.len.symm.trans second.len
  have eq := ProofDriver.read_eq first.data
  rw [addr,len,ProofDriver.read_eq second.data] at eq
  rwa [addr,← eq]

private theorem fixed : Bounds 12100 [99,104,101,99,107,101,100,32] := by
  exact ⟨⟨by decide,by decide,by decide⟩,by decide,by decide⟩

private theorem ending (kind : Nat) : Bounds 12108 ([32,98,121,32] ++ HostedProof.suffix kind) := by
  unfold HostedProof.suffix
  split <;> try split
  all_goals exact ⟨⟨by decide,by decide,by decide⟩,by decide,by decide⟩

private def Name (name : Cells) : Prop :=
  name ≠ [] ∧ name.length ≤ 131072 ∧ ∀ c ∈ name, c < 256

private theorem printed {kind : Nat} {names : List Cells} (log : Printed kind b names es)
    (good : ∀ name ∈ names, Name name) (endAt : b + (heading names).length ≤ hostWords)
    (hit : ev ∈ es) (cmd : HostedProof.Print a data ev) : Bounds a data := by
  induction log with
  | nil => contradiction
  | @cons cur name ns p q r es prefixLog middle suffixLog tail ih =>
    obtain ⟨⟨ne,cap,letters⟩,rest⟩ := List.forall_mem_cons.mp good
    have space : cur + name.length < hostWords := by
      cases ns with
      | nil => rw [HostedProof.heading_single,List.length_append] at endAt; simp at endAt; omega
      | cons y ys => rw [HostedProof.heading_cons,List.length_append,List.length_cons] at endAt; omega
    simp only [List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|hit
    · exact same cmd prefixLog fixed
    · exact same cmd middle ⟨⟨cap,by omega,by omega⟩,List.length_pos_iff.mpr ne,letters⟩
    · exact same cmd suffixLog (ending kind)
    cases ns with
    | nil => cases tail; contradiction
    | cons y ys =>
      rw [HostedProof.heading_cons,List.length_append,List.length_cons] at endAt
      exact ih rest (by omega) hit

private theorem names {j : Job} (valid : j.valid (ProofDriver.large (h 12012)) = true)
    (cap : ∀ name ∈ j.names, name.length ≤ 131072) : ∀ name ∈ j.names, Name name := by
  simp only [ProofJobs.Job.valid,Bool.and_eq_true] at valid
  intro name hit
  obtain ⟨ne,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid.1.2 name hit)
  refine ⟨fun eq => by rw [eq] at ne; contradiction,cap _ hit,?_⟩
  intro c hc
  have letter := List.all_eq_true.mp ok c hc
  change decide (c = 95 ∨ 48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122) = true at letter
  have := of_decide_eq_true letter
  omega

private theorem ordered {js : List Job} (ord : Ordered h io b js es)
    (cap : ∀ j ∈ js, ∀ name ∈ j.names, name.length ≤ 131072)
    (endAt : b + (wire js).length ≤ hostWords) (hit : ev ∈ es)
    (cmd : HostedProof.Print a data ev) : Bounds a data := by
  have print := cmd.command
  induction ord with
  | nil => contradiction
  | reject _ _ reset parse =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    have := reset.command
    have cmd' := parse.command
    unfold ProofDriver.parser at cmd'
    rcases hit with rfl|rfl <;> omega
  | decline _ _ _ reset parse restore check =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    have := reset.command
    have := restore.command
    have cmd' := parse.command
    have cmd'' := check.command
    unfold ProofDriver.parser at cmd' cmd''
    rcases hit with rfl|rfl|rfl|rfl <;> omega
  | @cons cur j js r p u c logs es valid _ reset parse restore check reports _ ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp cap
    simp only [List.mem_cons,List.mem_append] at hit
    have := reset.command
    have := restore.command
    have cmd' := parse.command
    have cmd'' := check.command
    unfold ProofDriver.parser at cmd' cmd''
    rw [ProofDriver.wire_cons,List.length_append,List.length_cons,List.length_append,
      List.length_cons] at endAt
    rcases hit with rfl|rfl|rfl|rfl|hit|hit
    · omega
    · omega
    · omega
    · omega
    · unfold Reports at reports
      split at reports
      · subst logs; contradiction
      · apply printed reports (names valid head) _ hit cmd
        rw [HostedProof.heading_end,HostedProof.textAt]
        omega
    · exact ih more (by unfold HostedProof.nextAt HostedProof.stopAt HostedProof.textAt; omega) hit

/-- Any reached print, including prints before a later failing job. The
source is needed only for the per-name cap, not for a successful verdict. -/
theorem bounds {large files} {p : Plan} (src : ProofGate.From large files p)
    (input : ProofDriver.Input h p.emit)
    (ord : Ordered h io (h 12000) (run h io).seen es)
    (hit : ev ∈ es) (cmd : HostedProof.Print a data ev) : Bounds a data := by
  have pre : ∃ rest, p.emit.jobs = (run h io).seen ++ rest := by
    rcases input.outcome io with ⟨ok,_⟩|⟨front,j,back,_,pos,_,_,stop⟩
    · exact ⟨[],by simp [ok]⟩
    · exact ⟨back,by simp [pos,stop]⟩
  obtain ⟨rest,eq⟩ := pre
  refine ordered ord (fun j hj _ hv => name_cap src (j := j) (by rw [eq]; exact List.mem_append_left _ hj) hv)
    ?_ hit cmd
  have total := congrArg List.length input.unpack.2
  rw [eq,ProofDriver.wire_append,List.length_append,ProofDriver.jobBytes,ProofDriver.read_length] at total
  have bound := of_decide_eq_true input.bounded
  unfold hostWords
  omega

end FormLang.Stage2.HostPort.Print
