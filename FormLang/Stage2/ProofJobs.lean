import Init

/-! The byte protocol between `module.form`, `compile.form` and `proofs.form`.
The two input parameters besides the published cells are the declaration
count and the large-frame selector. A raw proof verdict is not part of this
format. This proves the bounded framing algorithm, not execution of the
three guest programs or the derivation of a module from a directory. -/
namespace FormLang.Stage2.ProofJobs

abbrev Cells := List Nat

structure Job where
  kind : Nat
  names : List Cells
  text : Cells
  deriving DecidableEq

structure Module where
  language : Nat
  program : Cells
  jobs : List Job
  deriving DecidableEq

def budget (large : Bool) := if large then 786432 else 131072

def Job.heading (j : Job) := j.kind :: [10].intercalate j.names

def fields : List Job → List Cells
  | [] => [[]]
  | j :: js => j.heading :: j.text :: fields js

/-- An empty last field represents the mandatory last NUL, including when
there are no proofs and it terminates the program itself. -/
def Module.fields (m : Module) := (m.language :: m.program) :: ProofJobs.fields m.jobs

def Module.bytes (m : Module) := [0].intercalate m.fields

def count (js : List Job) := (js.flatMap Job.names).length

private def nameChar (x : Nat) :=
  decide (x = 95 ∨ 48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 90 ∨ 97 ≤ x ∧ x ≤ 122)

/-- These are the hosted reporting-name checks. The declaration parser also
checks identifier initials, uniqueness and scope, outside the job reader. -/
def Job.valid (large : Bool) (j : Job) : Bool :=
  decide (3 ≤ j.kind ∧ j.kind ≤ 5 ∧ j.names ≠ [] ∧
    (j.kind = 3 ∨ j.names.length = 1) ∧ j.heading.length ≤ budget large + 1 ∧
    0 < j.text.length ∧ j.text.length ≤
      if j.kind = 3 then budget large else if j.kind = 4 then 262144 else 131072) &&
  j.names.all (fun n => !n.isEmpty && n.all nameChar) &&
  j.text.all (fun c => decide (1 ≤ c ∧ c ≤ 127))

/-- The shared environment is one final job, never several disjoint
independently accepted prefixes. -/
def ordered : List Job → Bool
  | [] => true
  | j :: js => (j.kind != 3 || js.isEmpty) && ordered js

def Module.valid (large : Bool) (expected : Nat) (m : Module) : Bool :=
  decide ((m.language = 1 ∨ m.language = 2) ∧ m.program.length ≤ 131072 ∧
    m.bytes.length ≤ 1048576 ∧ expected ≤ 131072 ∧ count m.jobs = expected) &&
  m.program.all (fun c => decide (1 ≤ c ∧ c ≤ 255)) &&
  m.jobs.all (Job.valid large) && ordered m.jobs

private def readJobs : List Cells → Option (List Job)
  | [[]] => some []
  | (k :: ns) :: text :: rest =>
    (readJobs rest).map (⟨k, ns.splitOn 10, text⟩ :: ·)
  | _ => none

private def readFields : List Cells → Option Module
  | (k :: cs) :: rest => (readJobs rest).map (Module.mk k cs)
  | _ => none

def decode (large : Bool) (expected : Nat) (raw : Cells) : Option Module := do
  if raw.length > 1048576 then none else
  let m ← readFields (raw.splitOn 0)
  if m.valid large expected then some m else none

private theorem jobs_exact {parts : List Cells} {js} (h : readJobs parts = some js) :
    fields js = parts := by
  induction parts using readJobs.induct generalizing js with
  | case1 => cases h; rfl
  | case2 k ns text rest ih =>
    rw [readJobs] at h
    obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fields, Job.heading, List.intercalate_splitOn, ih found]
  | case3 => rw [readJobs] at h <;> first | assumption | contradiction

private theorem read_exact {raw : Cells} {m} (h : readFields (raw.splitOn 0) = some m) :
    m.bytes = raw := by
  have back : m.fields = raw.splitOn 0 := by
    generalize raw.splitOn 0 = bits at h ⊢
    unfold readFields at h
    split at h <;> try contradiction
    obtain ⟨js,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (_ :: ·) (jobs_exact found)
  rw [Module.bytes, back, List.intercalate_splitOn]

private theorem name_clean {large j} (ok : Job.valid large j = true) :
    (∀ n ∈ j.names, 10 ∉ n) ∧ 0 ∉ [10].intercalate j.names := by
  simp only [Job.valid, Bool.and_eq_true] at ok
  have clean : ∀ n ∈ j.names, 10 ∉ n ∧ 0 ∉ n := by
    intro n hn
    have chars := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1.2 n hn)).2
    exact ⟨fun h => by have := List.all_eq_true.mp chars 10 h; contradiction,
           fun h => by have := List.all_eq_true.mp chars 0 h; contradiction⟩
  refine ⟨fun n hn => (clean n hn).1, ?_⟩
  generalize j.names = ns at clean ⊢
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have head := (clean n (.head _)).2
    have tail := ih (fun m hm => clean m (.tail _ hm))
    cases ns with
    | nil => simpa using head
    | cons m ms => rw [List.intercalate_cons_of_ne_nil (by simp)]; simp [head,tail]

private theorem valid_jobs {large js} (ok : List.all js (Job.valid large) = true) :
    readJobs (fields js) = some js ∧ ∀ row ∈ fields js, 0 ∉ row := by
  induction js with
  | nil => simp [fields, readJobs]
  | cons j js ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨parsed,clean⟩ := ih rest
    obtain ⟨nl,nul⟩ := name_clean head
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at head
    have kind := head.1.1.1
    have text : 0 ∉ j.text := fun h => by
      have := List.all_eq_true.mp head.2 0 h
      contradiction
    refine ⟨?_, ?_⟩
    · rw [fields,Job.heading,readJobs,List.splitOn_intercalate 10 nl head.1.1.2.2.1,parsed]
      rfl
    · rw [fields,List.forall_mem_cons,List.forall_mem_cons]
      exact ⟨by simp [Job.heading,nul,show 0 ≠ j.kind by omega],text,clean⟩

private theorem valid_read {large expected m} (h : Module.valid large expected m = true) :
    readFields (m.bytes.splitOn 0) = some m := by
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨js,clean⟩ := valid_jobs h.1.2
  have code : 0 ∉ m.program := fun e => by
    have := List.all_eq_true.mp h.1.1.2 0 e
    contradiction
  have rows : ∀ row ∈ m.fields, 0 ∉ row := by
    have := h.1.1.1.1
    rw [Module.fields, List.forall_mem_cons]
    exact ⟨by simp [code,show 0 ≠ m.language by omega],clean⟩
  rw [Module.bytes,List.splitOn_intercalate 0 rows (by simp [Module.fields]),Module.fields,
    readFields,js]
  rfl

/-- Exact complete consumption in both directions. In particular two
different legal module/job lists never share an encoding. -/
theorem decode_iff {large expected raw m} : decode large expected raw = some m ↔
    m.valid large expected = true ∧ raw = m.bytes := by
  unfold decode
  constructor
  · intro hi
    split at hi <;> try contradiction
    obtain ⟨v,found,pass⟩ := Option.bind_eq_some_iff.mp hi
    split at pass <;> try contradiction
    cases pass
    exact ⟨by assumption,(read_exact found).symm⟩
  · rintro ⟨pass,rfl⟩
    have cap := pass
    simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at cap
    rw [ite_eq_right (Nat.not_lt.mpr cap.1.1.1.2.2.1),valid_read pass]
    simp [pass]

theorem complete {large expected raw m} (ok : decode large expected raw = some m) :
    count m.jobs = expected ∧ ordered m.jobs = true ∧
    ∀ j ∈ m.jobs, j.valid large = true := by
  have h := (decode_iff.mp ok).1
  simp only [Module.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2.2.2.2, h.2, List.all_eq_true.mp h.1.2⟩

theorem term_last {front j tail} (kind : Job.kind j = 3)
    (ok : ordered (front ++ j :: tail) = true) : tail = [] := by
  induction front with
  | nil => simp [ordered,kind] at ok; exact ok.1
  | cons _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem unique {large a b} (ha : Module.valid large (count a.jobs) a = true)
    (hb : Module.valid large (count b.jobs) b = true) (bytes : a.bytes = b.bytes) : a = b := by
  have left := valid_read ha
  rw [bytes,valid_read hb] at left
  exact (Option.some.inj left).symm

namespace Cases

private def mixed : Module := ⟨1,[70],[⟨5,[[120]],[65]⟩,⟨3,[[97],[98]],[80,10,81]⟩]⟩

-- Framing only. The payloads do not purport to be logical derivations.
theorem framing : decode true 3 [1,70,0,5,120,0,65,0,3,97,10,98,0,80,10,81,0] = some mixed ∧
    decode true 0 [1,70,0] = some ⟨1,[70],[]⟩ := by decide

theorem reject : decode true 2 mixed.bytes = none ∧
    decode true 3 (mixed.bytes.dropLast) = none ∧
    decode true 3 (mixed.bytes ++ [0]) = none ∧
    decode true 2 [1,70,0,3,120,0,65,0,4,98,0,81,0] = none ∧
    decode true 2 [1,70,0,4,120,10,98,0,65,0] = none ∧
    decode true 2 [1,70,0,3,120,10,0,65,0] = none ∧
    decode true 1 [1,70,0,4,120,0,128,0] = none := by decide

end Cases
end FormLang.Stage2.ProofJobs
