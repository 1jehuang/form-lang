import FormLang.Stage2.ProofDriverMemory

/-! The driver does not receive the list of jobs as an oracle. `pull`
consumes one NUL-terminated heading and nonempty ASCII body from the
remaining host cells, testing the count and final-term rule as it goes.
We model the effects observable at job boundaries, not the order of the
individual tests that all stop with diagnostic 1 before invoking a parser. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs

/-- Bounded reads including the terminating NUL, which is not in the value. -/
def cut : Nat → Cells → Option (Cells × Cells)
  | 0, _ | _, [] => none
  | n+1, x :: xs =>
    if x = 0 then some ([],xs) else (cut n xs).map fun (v,tail) => (x :: v,tail)

variable {n checked expected : Nat} {big : Bool} {j : Job} {js : List Job}
  {raw v rest : Cells} {m : Module}

theorem cut_iff : cut n raw = some (v,rest) ↔
    raw = v ++ 0 :: rest ∧ 0 ∉ v ∧ v.length < n := by
  induction n generalizing raw v rest with
  | zero => simp [cut]
  | succ n ih =>
    cases raw with
    | nil => simp [cut]
    | cons x xs =>
      rw [cut]
      split
      · rename_i zero
        subst x
        cases v <;> simp [eq_comm] <;> grind
      · rename_i nz
        rw [Option.map_eq_some_iff]
        cases v with
        | nil => simp [nz]
        | cons c vs =>
          simp only [Prod.exists,Prod.mk.injEq,List.cons.injEq,ih,List.cons_append,
            List.mem_cons,not_or,List.length_cons,Nat.succ_lt_succ_iff]
          constructor
          · rintro ⟨_,_,⟨rfl,clean,room⟩,⟨rfl,rfl⟩,rfl⟩
            exact ⟨⟨rfl,rfl⟩,⟨Ne.symm nz,clean⟩,room⟩
          · rintro ⟨⟨rfl,rfl⟩,⟨_,clean⟩,room⟩
            exact ⟨_,_,⟨rfl,clean,room⟩,⟨rfl,rfl⟩,rfl⟩

def wire (js : List Job) := [0].intercalate (fields js)

private theorem fields_ne : fields js ≠ [] := by cases js <;> simp [fields]

@[simp] theorem wire_nil : wire [] = [] := rfl

theorem wire_cons : wire (j :: js) = j.heading ++ 0 :: (j.text ++ 0 :: wire js) := by
  rw [wire,fields,List.intercalate_cons_of_ne_nil (by simp),
    List.intercalate_cons_of_ne_nil fields_ne]
  simp only [List.append_assoc,List.cons_append,List.nil_append,wire]

theorem bytes : m.bytes = m.language :: (m.program ++ 0 :: wire m.jobs) := by
  rw [Module.bytes,Module.fields,List.intercalate_cons_of_ne_nil fields_ne]
  simp only [List.append_assoc,List.cons_append,List.nil_append,wire]

theorem wire_append {xs ys : List Job} : wire (xs ++ ys) = wire xs ++ wire ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,wire_cons,ih,List.append_assoc]

theorem wire_empty : wire js = [] ↔ js = [] := by
  cases js <;> simp [wire_cons]

theorem count_cons : count (j :: js) = j.names.length + count js := by
  simp [count]

private theorem names (ok : j.valid big = true) :
    (∀ n ∈ j.names, 10 ∉ n) ∧ ∀ c ∈ [10].intercalate j.names, 0 < c ∧ c ≤ 127 := by
  simp only [Job.valid,Bool.and_eq_true] at ok
  have clean : ∀ n ∈ j.names, ∀ c ∈ n, 10 ≠ c ∧ 0 < c ∧ c ≤ 127 := by
    intro n hn c hc
    have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1.2 n hn)).2 c hc
    change decide (c = 95 ∨ 48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122) = true at valid
    have := of_decide_eq_true valid
    omega
  refine ⟨fun n hn h => (clean n hn 10 h).1 rfl,?_⟩
  generalize j.names = ns at clean ⊢
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have head := clean n (.head _)
    have tail := ih (fun m hm => clean m (.tail _ hm))
    cases ns with
    | nil => simpa using (show ∀ c ∈ n, 0 < c ∧ c ≤ 127 from fun c hc => (head c hc).2)
    | cons m ms =>
      rw [List.intercalate_cons_of_ne_nil (by simp),List.append_assoc,List.forall_mem_append,
        List.cons_append,List.nil_append,List.forall_mem_cons]
      exact ⟨fun c hc => (head c hc).2,by decide,tail⟩

theorem wire_ascii (valid : js.all (Job.valid big) = true) : ∀ c ∈ wire js, c ≤ 127 := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp valid
    have ns := (names ok).2
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [wire_cons,Job.heading,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨⟨by omega,fun c hc => (ns c hc).2⟩,by decide,?_,by decide,ih more⟩
    exact fun c hc => (of_decide_eq_true (List.all_eq_true.mp ok.2 c hc)).2

def cap (big : Bool) (kind : Nat) :=
  if kind = 3 then budget big else if kind = 4 then 262144 else 131072

/-- The guard `checked + count ≤ expected` on the last name is equivalent
at this boundary to testing it on every successive name. -/
def pull (big : Bool) (expected checked : Nat) : Cells → Option (Job × Cells)
  | [] => none
  | k :: xs => do
    let (ns,tail) ← cut (budget big + 1) xs
    let (text,rest) ← cut (cap big k + 1) tail
    let j : Job := ⟨k,ns.splitOn 10,text⟩
    if j.valid big = true ∧ checked + j.names.length ≤ expected ∧ (k = 3 → rest = []) then
      some (j,rest)
    else none

theorem pull_iff : pull big expected checked raw = some (j,rest) ↔
    raw = j.heading ++ 0 :: (j.text ++ 0 :: rest) ∧ j.valid big = true ∧
    checked + j.names.length ≤ expected ∧ (j.kind = 3 → rest = []) := by
  constructor
  · intro hit
    cases raw with
    | nil => contradiction
    | cons k xs =>
      rw [pull] at hit
      obtain ⟨⟨ns,tail⟩,head,next⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨text,left⟩,body,done⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨rfl,_⟩ := cut_iff.mp head
      obtain ⟨rfl,_⟩ := cut_iff.mp body
      dsimp only at done
      split at done <;> try contradiction
      rename_i good
      cases done
      exact ⟨by simp [Job.heading,List.intercalate_splitOn],good⟩
  · rintro ⟨rfl,valid,le,last⟩
    obtain ⟨sep,clean⟩ := names valid
    have bounds := valid
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at bounds
    simp only [Job.heading,List.length_cons] at bounds
    have notEmpty := bounds.1.1.2.2.1
    have hd : cut (budget big + 1) ([10].intercalate j.names ++ 0 :: (j.text ++ 0 :: rest)) =
        some ([10].intercalate j.names,j.text ++ 0 :: rest) :=
      cut_iff.mpr ⟨rfl,fun h => (Nat.lt_irrefl _) (clean 0 h).1,by omega⟩
    have body : cut (cap big j.kind + 1) (j.text ++ 0 :: rest) = some (j.text,rest) := by
      refine cut_iff.mpr ⟨rfl,?_,Nat.lt_succ_of_le bounds.1.1.2.2.2.2.2.2⟩
      intro h
      have := List.all_eq_true.mp bounds.2 0 h
      contradiction
    rw [Job.heading,List.cons_append,pull]
    refine Option.bind_eq_some_iff.mpr ⟨_,hd,Option.bind_eq_some_iff.mpr ⟨_,body,?_⟩⟩
    simp only [List.splitOn_intercalate 10 sep notEmpty]
    exact ite_eq_left ⟨valid,le,last⟩

/-- Exact first job and exact remaining bytes. No success of a proof or
parser is involved. This includes the term-last and expected-count tests. -/
theorem pull_wire (valid : j.valid big = true) (order : ordered (j :: js) = true)
    (total : checked + count (j :: js) = expected) :
    pull big expected checked (wire (j :: js)) = some (j,wire js) := by
  rw [count_cons] at total
  exact pull_iff.mpr ⟨wire_cons,valid,by omega,fun kind =>
    wire_empty.mpr (term_last (front := []) kind order)⟩

def jobBytes (h : RAM) := read h (h 12000) (h 12001 - h 12000)

/-- The complete module envelope is independently checkable on the four
caller fields. No assertion about proof jobs after the call. -/
structure Input (h : RAM) (m : Module) : Prop where
  bounded : header h = true
  clean : 0 ∉ (snapshot h).source
  decoded : decode (large (h 12012)) (h 12004)
    (m.language :: ((snapshot h).source ++ 0 :: jobBytes h)) = some m

variable {h : RAM}

/-- The program terminator is determined by the actual, independently
bounded source span. A longer span cannot swallow part of a job. -/
theorem Input.unpack (src : Input h m) :
    (snapshot h).source = m.program ∧ jobBytes h = wire m.jobs := by
  obtain ⟨good,equal⟩ := decode_iff.mp src.decoded
  rw [bytes,List.cons.injEq] at equal
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at good
  have clean : 0 ∉ m.program := by
    intro zero
    have := List.all_eq_true.mp good.1.1.2 0 zero
    contradiction
  have a : cut 131073 ((snapshot h).source ++ 0 :: jobBytes h) =
      some ((snapshot h).source,jobBytes h) :=
    cut_iff.mpr ⟨rfl,src.clean,Nat.lt_succ_of_le (spans src.bounded).2.1⟩
  have b : cut 131073 ((snapshot h).source ++ 0 :: jobBytes h) = some (m.program,wire m.jobs) :=
    cut_iff.mpr ⟨equal.2,clean,Nat.lt_succ_of_le good.1.1.1.2.1⟩
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

theorem Input.jobs (src : Input h m) : count m.jobs = h 12004 ∧ ordered m.jobs = true ∧
    m.jobs.all (Job.valid (large (h 12012))) = true := by
  obtain ⟨sum,ordered,each⟩ := complete src.decoded
  exact ⟨sum,ordered,List.all_eq_true.mpr each⟩

end FormLang.Stage2.ProofDriver
