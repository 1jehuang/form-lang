import FormLang.Architecture.ServiceResidentRawRun

/-! Charge only the completed samples. A quiet low mask has no last poll:
j then ends before that wait. A failed poll is counted but its byte is not. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {limit : Nat} {tag : Tag}

def Samples (status : Status) (limit j : Nat) (xs : List Op) (tag : Tag) : Prop :=
  ∃ ops pass idle fixed, Walk status 0 ops j pass xs ∧
    Abort.Split status 0 ops j pass xs idle fixed ∧ j = idle + fixed ∧
    fixed ≤ (286 + 5165*limit)*1000000 ∧ xs.length + (if pass then 0 else 1) ≤ j ∧
    (pass = true → xs = ops) ∧
    (pass = false → tag = .rejected ∧ ResidentPoll.Refusal status 0 ops j xs)

private theorem account (path : Walk status 0 ops j pass xs)
    (fixed : ops.length - Traffic.idles ops ≤ 286 + 5165*limit)
    (full : pass = true → xs = ops) (loss : pass = false → tag = .rejected) :
    Samples status limit j xs tag := by
  obtain ⟨idle,n,split,eq,le,low⟩ := Abort.cost path
  refine ⟨_,_,idle,n,path,split,by simpa using eq,
    Nat.le_trans le (Nat.mul_le_mul_right _ fixed),by simpa using low,full,?_⟩
  rintro rfl
  exact ⟨loss rfl,ResidentPoll.refusal path⟩

private theorem paid {cap : Nat} (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (eq : Boundary h bs s front) (more : bs.length < limit) (bound : cap ≤ 5165)
    (m : ResidentPoll.Meter status i ops cap j pass xs) (loss : pass = false → tag = .rejected) :
    Samples status limit j (front ++ xs) tag := by
  refine account (c.moved.append m.run) (Nat.le_trans (measured c eq m) (by omega))
    (fun t => by rw [m.full t]) loss

theorem Result.timed (r : Result ram x f status limit j xs tag) : Samples status limit j xs tag := by
  cases r with
  | opening bad =>
    cases bad with
    | @malformed n pass fit path full _ _ _ =>
      have seven : "FORM16\n".toUTF8.toList.length = 7 := by decide +kernel
      refine account path ?_ full (by simp)
      unfold greet short
      split <;> simp only [Traffic.send, Traffic.receive, List.length_map, List.length_append,
        putLE_length, seven] <;> omega
    | interrupted ok m _ =>
      have := (Abort.header_shape ok).2.1
      exact account m.run (by omega) m.full (by simp)
  | online endAt c eq =>
    exact account c.moved (by rw [← endAt]; exact front_bound c eq) (by simp) (by simp)
  | waiting more c eq _ =>
    exact account c.moved (Nat.le_trans (front_bound c eq) (by omega)) (by simp) (by simp)
  | failed more c eq loss =>
    obtain ⟨_,_,_,cap,m,_⟩ := loss
    exact paid c eq more cap m (by simp)
  | stopped more done =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := done.endState
    have lim := (Traffic.session_exact run.wire).limit
    rw [← run.traffic.data] at lim
    exact account done.walk (by rw [run.traffic.idle]; omega) (by simp) (by simp)

/-- Every finite receipt fixes its own poll result under changes strictly
beyond the consumed samples. This says nothing about resuming a quiet wait. -/
theorem Samples.causal (m : Samples status limit j xs tag) {t : Status}
    (agree : ∀ n, n < j → t n = status n) : Samples t limit j xs tag := by
  obtain ⟨ops,pass,idle,fixed,path,split,eq,high,low,full,bad⟩ := m
  have other := Abort.causal path (fun n _ lt => agree n lt)
  have transport {i k ps moved p a b} (s : Abort.Split status i ps k p moved a b) :
      i ≤ k ∧ (k ≤ j → Abort.Split t i ps k p moved a b) := by
    induction s with
    | done => exact ⟨Nat.le_refl _,fun _ => .done _⟩
    | @stop i k op ops q =>
      have one : Walk status i [op] k false [] := .stop q
      obtain ⟨_,_,_,_,_,lo⟩ := Abort.cost one
      refine ⟨by omega,fun le => ?_⟩
      cases Abort.causal one (t := t) (fun n _ lt => agree n (Nat.lt_of_lt_of_le lt le)) with
      | stop r => exact .stop r
    | @move i mid k op ops pass ys idle fixed q _ ih =>
      have one : Walk status i [op] mid true [op] := .move q (.done _)
      obtain ⟨_,_,_,_,_,lo⟩ := Abort.cost one
      refine ⟨Nat.le_trans (by omega) ih.1,fun le => ?_⟩
      have lim := Nat.le_trans ih.1 le
      cases Abort.causal one (t := t) (fun n _ lt => agree n (Nat.lt_of_lt_of_le lt lim)) with
      | move r tail => cases tail; exact .move r (ih.2 le)
  refine ⟨_,_,_,_,other,(transport split).2 (Nat.le_refl _),eq,high,low,full,?_⟩
  rintro rfl
  exact ⟨(bad rfl).1,ResidentPoll.refusal other⟩

#print axioms Result.timed
#print axioms Samples.causal
end FormLang.Architecture.ServiceResident.Raw
