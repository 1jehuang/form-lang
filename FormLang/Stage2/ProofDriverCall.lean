import FormLang.Stage2.ProofDriverWire

/-! `invoke` through `accepted`, including the before-checker failure
paths. Replies are arbitrary returning guest RAMs. The job key indexes the
observations (planned names are unique), it is *not* sent as a privileged
argument to the guest. The only call arguments are slot and staged RAM. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs SelfHost

abbrev Ports := Job → Nat → RAM → RAM

def parsed (h : RAM) (io : Ports) (j : Job) := io j (parser j.kind) (parserInput h j)

def src (j : Job) := if j.kind = 5 then 524288 + 1572864 else 524288 + 524288

/-- The *reported* length, not a guessed parser-image extent. -/
def frame (h : RAM) (io : Ports) (j : Job) :=
  let m := parsed h io j
  read m (src j) (m 524287)

def checked (h : RAM) (io : Ports) (j : Job) :=
  io j (parser j.kind + 1) (restore h (frame h io j))

/-- 0 means proceed to `stage`. No reading of the unbounded parser slice
is necessary on failure of the header tests. -/
def precheck (h : RAM) (io : Ports) (j : Job) : Nat :=
  let m := parsed h io j
  if m 524287 = 0 ∨ m 524286 ≠ 0 then 2
  else if !extent j (h 12003) (m 524287) then 3
  else if guardFrame (large (h 12012)) (snapshot h).image j (m 524285) (frame h io j) then 0
  else 3

/-- Fields 12006 through 12009. `report` only consults the index on
parser and checker failures. A commit-count mismatch is a frame fault. -/
structure Fault where
  error : Nat
  kind : Nat
  code : Nat := 0
  index : Nat := 0
  deriving DecidableEq

def badFrame (j : Job) : Fault := { error := 3, kind := j.kind }

def attempt (h : RAM) (io : Ports) (j : Job) : Option Fault :=
  let status := precheck h io j
  if status = 2 then
    let m := parsed h io j
    some ⟨2,j.kind,m 524286,if j.kind = 3 then m 524285 else 1⟩
  else if status ≠ 0 then some (badFrame j)
  else
    let u := checked h io j
    if u 524287 ≠ 1 then some ⟨4,j.kind,0,if j.kind = 3 then u 524286 else 1⟩
    else if j.kind = 3 ∧ u 524286 ≠ j.names.length then some (badFrame j)
    else none

variable {h : RAM} {io : Ports} {j : Job} {w : Cells}

@[simp] theorem frame_length : (frame h io j).length = parsed h io j 524287 := read_length

theorem frame_at : At (parsed h io j) (src j) (frame h io j) := read_at

theorem frame_eq (here : At (parsed h io j) (src j) w)
    (len : parsed h io j 524287 = w.length) : frame h io j = w := by
  rw [frame,len,read_eq here]

theorem precheck_iff : precheck h io j = 0 ↔
    parsed h io j 524287 ≠ 0 ∧ parsed h io j 524286 = 0 ∧
    guardFrame (large (h 12012)) (snapshot h).image j (parsed h io j 524285) (frame h io j) = true := by
  have need : guardFrame (large (h 12012)) (snapshot h).image j (parsed h io j 524285)
      (frame h io j) = true → extent j (h 12003) (parsed h io j 524287) = true := by
    intro ok
    have size := (Bool.and_eq_true_iff.mp ok).1
    simpa only [frame_length,snapshot,read_length] using size
  unfold precheck
  dsimp only
  split
  · rename_i bad
    exact iff_of_false (by decide) fun ok => bad.elim ok.1 (fun e => e ok.2.1)
  · rename_i ok
    simp only [ne_eq,not_or,Decidable.not_not] at ok
    rw [and_iff_right ok.1,and_iff_right ok.2]
    split
    · rename_i bad
      exact iff_of_false (by decide) fun valid => by rw [need valid] at bad; contradiction
    · split <;> simp_all

/-- Neither a parser declaration count nor a set verdict word on its own
makes the driver advance. This is an iff on *arbitrary* returned RAMs. -/
theorem attempt_iff : attempt h io j = none ↔ precheck h io j = 0 ∧
    checked h io j 524287 = 1 ∧ (j.kind = 3 → checked h io j 524286 = j.names.length) := by
  unfold attempt
  dsimp only
  split
  · rename_i two
    simp [two]
  split
  · rename_i bad
    simp [bad]
  · rename_i ok
    simp only [ne_eq,Decidable.not_not] at ok
    by_cases bit : checked h io j 524287 = 1
    · by_cases term : j.kind = 3 <;> simp [ok,bit,term]
    · simp [ok,bit]

theorem frame_room (head : header h = true) (valid : j.valid (large (h 12012)) = true)
    (proceed : precheck h io j = 0) :
    let n := (frame h io j).length
    0 < n ∧ src j + n ≤ 16777216 ∧ 4000000 + n < 6000000 ∧ 524288 + n ≤ 1600000 := by
  obtain ⟨_,_,guarded⟩ := precheck_iff.mp proceed
  have fits := room valid (spans head).1 (Bool.and_eq_true_iff.mp guarded).1
  dsimp only [src]
  split <;> omega

/-- One ordered, committed environment. The scan counts only 7/8 pairs,
while the final return count is read from the freshly restaged call. -/
theorem committed (kind : j.kind = 3) (ok : attempt h io j = none) :
    let w := frame h io j
    parsed h io j 524285 = j.names.length ∧ ProofTerms.Opcodes w.tail ∧
      (TermKernel.commits w.tail).length = j.names.length ∧
      checked h io j 524286 = j.names.length ∧ checked h io j 524287 = 1 := by
  obtain ⟨pre,bit,total⟩ := attempt_iff.mp ok
  obtain ⟨_,declared,_,_,_,ops,commits⟩ := (term_guard kind).mp (precheck_iff.mp pre).2.2
  exact ⟨declared,ops,commits,total kind,bit⟩

theorem partial_commit (kind : j.kind = 3) (pre : precheck h io j = 0)
    (positive : checked h io j 524287 = 1) (wrong : checked h io j 524286 ≠ j.names.length) :
    attempt h io j = some (badFrame j) := by simp [attempt,pre,positive,kind,wrong]

/-- Any parser/frame rejection is independent of *all* checker replies. -/
theorem before_checker {other : Ports}
    (same : io j (parser j.kind) (parserInput h j) = other j (parser j.kind) (parserInput h j))
    (bad : precheck h io j ≠ 0) : attempt h io j = attempt h other j := by
  have eq : parsed h io j = parsed h other j := same
  have status : precheck h other j = precheck h io j := by
    simp only [precheck,frame,←eq]
    rfl
  simp only [attempt,status,bad,ne_eq,not_false_eq_true,ite_true,←eq]

end FormLang.Stage2.ProofDriver
