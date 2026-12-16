import FormLang.Stage2.ProofDriverRun

/-! The caller-visible words 12005..12011. The output projection writes
only these seven cells onto arbitrary RAM. It does not describe the other
scratch words or the output stream of reporting port 2. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs SelfHost

/-- `report_name` indexes the original, validated host names, not guest
RAM. Out-of-range indices leave the initialized zero address and length. -/
def locate : Nat → Nat → List Cells → Nat × Nat
  | _, 0, _ | _, _, [] => (0,0)
  | a, 1, n :: _ => (a,n.length)
  | a, k+2, n :: ns => locate (a+n.length+1) (k+1) ns

theorem locate_at (front : List Cells) (n : Cells) (back : List Cells) (a : Nat) :
    locate a (front.length+1) (front ++ n :: back) =
      (a + (front.flatMap fun x => x ++ [10]).length,n.length) := by
  induction front generalizing a with
  | nil => simp [locate]
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,locate,ih,List.flatMap_cons,
      List.length_append,List.length_nil,Nat.add_assoc,Nat.zero_add]

theorem locate_miss {names : List Cells} {k a : Nat} (bad : k = 0 ∨ names.length < k) :
    locate a k names = (0,0) := by
  induction names generalizing k a with
  | nil => cases k <;> simp [locate]
  | cons n ns ih =>
    rw [List.length_cons] at bad
    match k with
    | 0 => rfl
    | 1 => omega
    | k+2 => exact ih (by omega)

def position (start : Nat) (seen : List Job) (f : Fault) : Nat × Nat :=
  match seen.getLast? with
  | none => (0,0)
  | some j => locate (start + (wire seen.dropLast).length + 1) f.index j.names

def status (start : Nat) (r : Result) : Cells :=
  match r.fault with
  | none => [1,0,0,0,0,0,0]
  | some f =>
    let pos := position start r.seen f
    [0,f.error,f.kind,f.code,f.index,pos.1,pos.2]

def output (h : RAM) (io : Ports) (dst : RAM) := write dst 12005 (status (h 12000) (run h io))

def verdict (h : RAM) (io : Ports) := output h io h 12005

variable {h dst : RAM} {io : Ports} {m : Module} {j : Job} {f : Fault}

theorem output_at : At (output h io dst) 12005 (status (h 12000) (run h io)) := write_at

theorem output_read : read (output h io dst) 12005 7 = status (h 12000) (run h io) := by
  have eq := read_eq (output_at (h := h) (io := io) (dst := dst))
  have len : (status (h 12000) (run h io)).length = 7 := by
    unfold status
    split <;> rfl
  rwa [len] at eq

theorem output_flag : output h io dst 12005 = if (run h io).fault = none then 1 else 0 := by
  have here := output_at (h := h) (io := io) (dst := dst)
  cases eq : (run h io).fault <;> simp only [status,eq,SelfHost.Stage1.At_cons] at here ⊢
  · exact here.1
  · exact here.1

theorem verdict_iff : verdict h io = 1 ↔ (run h io).fault = none := by
  rw [verdict,output_flag]; split <;> simp_all

theorem reject_iff : verdict h io = 0 ↔ (run h io).fault ≠ none := by
  rw [verdict,output_flag]; split <;> simp_all

/-- Exact terminal words on a successful return, even if the preceding
invocation had left a nonzero failure code or offending-name address. -/
theorem success_status (ok : verdict h io = 1) :
    At (output h io dst) 12005 [1,0,0,0,0,0,0] := by
  have here := output_at (h := h) (io := io) (dst := dst)
  rw [status,verdict_iff.mp ok] at here
  exact here

/-- Prefix, failure code and diagnostic index all refer to the *same*
first failing job. Later guest responses are unconstrained. -/
theorem Input.failure_status {front back : List Job} (input : Input h m)
    (pos : m.jobs = front ++ j :: back) (first : ∀ k ∈ front, attempt h io k = none)
    (failed : attempt h io j = some f) :
    let loc := locate (h 12000 + (wire front).length + 1) f.index j.names
    At (output h io dst) 12005 [0,f.error,f.kind,f.code,f.index,loc.1,loc.2] := by
  have here := output_at (h := h) (io := io) (dst := dst)
  rw [input.fail_stop pos first failed] at here
  simpa [status,position] using here

/-- Exact caller branch on the final RAM cell. The guard-only part and the
checker replies remain independent until the final conjunction. -/
theorem Input.verdict_iff (input : Input h m) : verdict h io = 1 ↔
    ∀ j ∈ m.jobs, precheck h io j = 0 ∧ checked h io j 524287 = 1 ∧
      (j.kind = 3 → checked h io j 524286 = j.names.length) :=
  ProofDriver.verdict_iff.trans input.success_iff

end FormLang.Stage2.ProofDriver
