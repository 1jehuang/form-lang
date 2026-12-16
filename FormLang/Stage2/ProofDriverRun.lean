import FormLang.Stage2.ProofDriverCall

/-! `next_job` to `finish` in slot 21. The only index bound is remaining
wire bytes. `seen` instruments parser invocations, not checked declarations:
a failing parsed job is seen but its names do not contribute to `total`.
No execution or success of any later job is needed on a failing path. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs

structure Result where
  seen : List Job
  total : Nat
  fault : Option Fault
  deriving DecidableEq

def Result.cons (r : Result) (j : Job) : Result := {r with seen := j :: r.seen}

def malformed (total kind : Nat) : Result :=
  ⟨[],total,some { error := 1, kind }⟩

def finish (expected total prior : Nat) : Result :=
  if total = expected then ⟨[],total,none⟩ else malformed total prior

/-- `prior` keeps the last kind on a count error at end of input. `pull`
checks that no individual job overshoots the remaining name count. -/
def walk (big : Bool) (expected : Nat) (call : Job → Option Fault) :
    Nat → Cells → Nat → Nat → Result
  | _, [], total, prior => finish expected total prior
  | 0, k :: _, total, _ => malformed total k
  | fuel+1, k :: xs, total, _ =>
    match pull big expected total (k :: xs) with
    | none => malformed total k
    | some (j,rest) =>
      match call j with
      | some fault => ⟨[j],total,some fault⟩
      | none => (walk big expected call fuel rest (total+j.names.length) j.kind).cons j

def run (h : RAM) (io : Ports) : Result :=
  if header h then walk (large (h 12012)) (h 12004) (attempt h io)
    (h 12001 - h 12000) (jobBytes h) 0 0
  else malformed 0 0

/-- Just those jobs on which the checker was reached. -/
def Called (h : RAM) (io : Ports) (j : Job) : Prop :=
  j ∈ (run h io).seen ∧ precheck h io j = 0

/-- Module walk over the *decoded* list. No indexes, byte guards, fuel or
extra count check. We prove that it returns exactly `run`, not merely that
one successful trace of `run` can be arranged after decoding. -/
def process (call : Job → Option Fault) (total : Nat) : List Job → Result
  | [] => ⟨[],total,none⟩
  | j :: js =>
    match call j with
    | some fault => ⟨[j],total,some fault⟩
    | none => (process call (total + j.names.length) js).cons j

variable {h : RAM} {io : Ports} {big : Bool} {expected total prior fuel : Nat}
  {j : Job} {js : List Job} {m : Module} {raw : Cells} {call : Job → Option Fault}

theorem walk_wire (valid : js.all (Job.valid big) = true) (order : ordered js = true)
    (names : total + count js = expected) (bound : (wire js).length ≤ fuel) :
    walk big expected call fuel (wire js) total prior = process call total js := by
  induction js generalizing total prior fuel with
  | nil =>
    simp [count] at names
    simp [walk,finish,names,process]
  | cons j js ih =>
    obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp valid
    have head := pull_wire good order names
    have eq : wire (j :: js) = j.kind :: ([10].intercalate j.names ++ 0 ::
        (j.text ++ 0 :: wire js)) := by rw [wire_cons]; rfl
    rw [eq] at head bound ⊢
    simp only [List.length_cons,List.length_append] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      have next := ih (total := total + j.names.length) (prior := j.kind) (fuel := n)
        more (Bool.and_eq_true_iff.mp order).2 (by rw [count_cons] at names; omega) (by omega)
      rw [walk,head,process]
      simp only [next]

theorem Input.agree (input : Input h m) : run h io = process (attempt h io) 0 m.jobs := by
  obtain ⟨sum,order,valid⟩ := input.jobs
  rw [run,ite_eq_left input.bounded,input.unpack.2]
  refine walk_wire valid order (by simpa using sum) ?_
  rw [←input.unpack.2,jobBytes,read_length]
  exact Nat.le_refl _

/-- Arbitrary malformed data, not just successful `decode` inputs. A
complete result implies lossless decomposition with the expected count,
ordering and lengths. This direction needs no fuel premise. -/
structure Consumed (big : Bool) (expected total : Nat) (call : Job → Option Fault)
    (raw : Cells) (r : Result) : Prop where
  exactWire : raw = wire r.seen
  valid : r.seen.all (Job.valid big) = true
  order : ordered r.seen = true
  counted : total + count r.seen = expected
  finalCount : r.total = expected
  accepted : ∀ j ∈ r.seen, call j = none

private theorem consume_empty (ok : (finish expected total prior).fault = none) :
    Consumed big expected total call [] (finish expected total prior) := by
  unfold finish at ok ⊢
  split at ok <;> try contradiction
  rename_i eq
  rw [ite_eq_left eq]
  exact ⟨rfl,rfl,rfl,eq,eq,by simp⟩

theorem walk_consumed (ok : (walk big expected call fuel raw total prior).fault = none) :
    Consumed big expected total call raw (walk big expected call fuel raw total prior) := by
  induction fuel generalizing raw total prior with
  | zero =>
    cases raw with
    | nil => exact consume_empty ok
    | cons => contradiction
  | succ n ih =>
    cases raw with
    | nil => exact consume_empty ok
    | cons k xs =>
      rw [walk] at ok ⊢
      cases head : pull big expected total (k :: xs) with
      | none => rw [head] at ok; contradiction
      | some pair =>
        obtain ⟨j,rest⟩ := pair
        rw [head] at ok
        dsimp only at ok ⊢
        cases decision : call j with
        | some => simp [decision] at ok
        | none =>
          rw [decision] at ok
          let r := walk big expected call n rest (total + j.names.length) j.kind
          change r.fault = none at ok
          change Consumed big expected total call (k :: xs) (r.cons j)
          have tail : Consumed big expected (total + j.names.length) call rest r := ih ok
          obtain ⟨wireHead,valid,_,last⟩ := pull_iff.mp head
          refine ⟨?_,?_,?_,?_,tail.finalCount,?_⟩
          · exact wireHead.trans (by rw [tail.exactWire]; exact wire_cons.symm)
          · exact Bool.and_eq_true_iff.mpr ⟨valid,tail.valid⟩
          · apply Bool.and_eq_true_iff.mpr
            refine ⟨?_,tail.order⟩
            by_cases term : j.kind = 3
            · have empty := wire_empty.mp (tail.exactWire.symm.trans (last term))
              simp [empty]
            · simp [term]
          · change total + count (j :: r.seen) = expected
            rw [count_cons,←Nat.add_assoc]
            exact tail.counted
          · exact List.forall_mem_cons.mpr ⟨decision,tail.accepted⟩

/-- Acceptance on completely untrusted RAM yields the exact consumed
stream, without assuming even the input header guards. -/
theorem consumed (ok : (run h io).fault = none) :
    header h = true ∧ Consumed (large (h 12012)) (h 12004) 0 (attempt h io) (jobBytes h) (run h io) := by
  unfold run at ok ⊢
  split at ok <;> try contradiction
  rename_i bounded
  rw [ite_eq_left bounded]
  exact ⟨bounded,walk_consumed ok⟩

/-- Complete job coverage, not just the absence of any known failing
checker. In particular no empty successful prefix can justify a nonempty
module. -/
theorem process_success : (process call total js).fault = none ↔ ∀ j ∈ js, call j = none := by
  induction js generalizing total with
  | nil => simp [process]
  | cons j js ih =>
    rw [process,List.forall_mem_cons]
    cases e : call j <;> simp [Result.cons,ih]

theorem processed (all : ∀ j ∈ js, call j = none) :
    process call total js = ⟨js,total + count js,none⟩ := by
  induction js generalizing total with
  | nil => simp [process,count]
  | cons j js ih =>
    obtain ⟨ok,more⟩ := List.forall_mem_cons.mp all
    simp [process,ok,ih more,Result.cons,count_cons,Nat.add_assoc]

theorem Input.success_iff (input : Input h m) : (run h io).fault = none ↔
    ∀ j ∈ m.jobs, precheck h io j = 0 ∧ checked h io j 524287 = 1 ∧
      (j.kind = 3 → checked h io j 524286 = j.names.length) := by
  simp only [input.agree,process_success,attempt_iff]

theorem Input.all (input : Input h m) (ok : (run h io).fault = none) :
    run h io = ⟨m.jobs,h 12004,none⟩ ∧ ∀ j ∈ m.jobs, Called h io j := by
  have jobs := input.success_iff.mp ok
  have same : run h io = ⟨m.jobs,h 12004,none⟩ := by
    rw [input.agree,processed (fun j hit => attempt_iff.mpr (jobs j hit)),input.jobs.1,Nat.zero_add]
  exact ⟨same,fun j hit => ⟨by rw [same]; exact hit,(jobs j hit).1⟩⟩

/-- No suffix invocation on failure. Works for every failing index, and
for an empty prefix. `total` excludes the failed job even for a positive
term flag followed by a commit-count fault. -/
theorem stopped {front back : List Job} {f : Fault}
    (first : ∀ k ∈ front, call k = none) (failed : call j = some f) :
    process call total (front ++ j :: back) = ⟨front ++ [j],total + count front,some f⟩ := by
  induction front generalizing total with
  | nil => simp [process,failed,count]
  | cons x xs ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp first
    simp [process,head,ih more,Result.cons,count_cons,Nat.add_assoc]

theorem Input.fail_stop {front back : List Job} {f : Fault} (input : Input h m)
    (position : m.jobs = front ++ j :: back) (first : ∀ k ∈ front, attempt h io k = none)
    (failed : attempt h io j = some f) : run h io = ⟨front ++ [j],count front,some f⟩ := by
  rw [input.agree,position,stopped first failed,Nat.zero_add]

private theorem split_failure (failed : ¬∀ k ∈ js, call k = none) :
    ∃ front j back f, js = front ++ j :: back ∧ (∀ k ∈ front, call k = none) ∧ call j = some f := by
  induction js with
  | nil => exact (failed (by simp)).elim
  | cons x xs ih =>
    cases one : call x with
    | some f => exact ⟨[],x,xs,f,rfl,by simp,one⟩
    | none =>
      obtain ⟨front,j,back,f,eq,first,fail⟩ := ih fun all =>
        failed (List.forall_mem_cons.mpr ⟨one,all⟩)
      exact ⟨x :: front,j,back,f,congrArg (x :: ·) eq,List.forall_mem_cons.mpr ⟨one,first⟩,fail⟩

/-- No success hypothesis. Every returning execution on a decoded module
matches exactly one complete checked stream or stops at its first fault. -/
theorem Input.outcome (input : Input h m) (io : Ports) :
    (run h io = ⟨m.jobs,h 12004,none⟩ ∧ ∀ k ∈ m.jobs, attempt h io k = none) ∨
    ∃ front j back f, m.jobs = front ++ j :: back ∧ (∀ k ∈ front, attempt h io k = none) ∧
      attempt h io j = some f ∧ run h io = ⟨front ++ [j],count front,some f⟩ := by
  by_cases ok : ∀ k ∈ m.jobs, attempt h io k = none
  · exact .inl ⟨(input.all (input.agree.symm ▸ process_success.mpr ok)).1,ok⟩
  · obtain ⟨front,j,back,f,pos,first,fail⟩ := split_failure ok
    exact .inr ⟨front,j,back,f,pos,first,fail,input.fail_stop pos first fail⟩

/-- The non-job checks of `compile.form`. Slot 21 cannot establish the
language tag or the contents of the normalized program on its own. -/
structure Envelope (h : RAM) (lang : Nat) : Prop where
  language : lang = 1 ∨ lang = 2
  source : ∀ c ∈ (snapshot h).source, 1 ≤ c ∧ c ≤ 255
  size : (lang :: ((snapshot h).source ++ 0 :: jobBytes h)).length ≤ 1048576
  count : h 12004 ≤ 131072

/-- Converse at the wire boundary. In particular there is no prior
assumption that the parser was called once per required job. -/
theorem input_of_run {lang : Nat} (env : Envelope h lang) (ok : (run h io).fault = none) :
    Input h ⟨lang,(snapshot h).source,(run h io).seen⟩ := by
  obtain ⟨bound,c⟩ := consumed ok
  have raw : lang :: ((snapshot h).source ++ 0 :: jobBytes h) =
      (Module.mk lang (snapshot h).source (run h io).seen).bytes := by
    rw [bytes,c.exactWire]
  refine ⟨bound,fun e => Nat.not_succ_le_zero _ (env.source 0 e).1,decode_iff.mpr ⟨?_,raw⟩⟩
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨env.language,(spans bound).2.1,?_,env.count,by simpa using c.counted⟩,
    List.all_eq_true.mpr (fun x hx => decide_eq_true (env.source x hx))⟩,c.valid⟩,c.order⟩
  rw [←raw]
  exact env.size

end FormLang.Stage2.ProofDriver
