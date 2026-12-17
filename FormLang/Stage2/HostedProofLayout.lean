import FormLang.Stage2.HostedProofCuts
import FormLang.Stage2.ProofDriverPrepare

/-! Recover disjoint buffer bases from the actual preparation call. The
remaining `wire` and count shrink together at `next_job`, including the
terminal NUL of each payload. No extra padding or separation is assumed. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {dirty h : RAM} {sel expected : Nat} {raw image payload : Cells}
  {m : Module} {j : Job} {js : List Job} {a n : Nat}

theorem Layout.prepared (setup : prepare dirty sel expected raw image payload = some h)
    (input : Input h m) : Layout h := by
  have valid := (decode_iff.mp input.decoded).1
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  unfold prepare at setup
  obtain ⟨_,_,setup⟩ := Option.bind_eq_some_iff.mp setup
  cases raw with
  | nil => contradiction
  | cons lang tail =>
    obtain ⟨_,_,setup⟩ := Option.bind_eq_some_iff.mp setup
    obtain ⟨⟨program,jobs⟩,_,setup⟩ := Option.bind_eq_some_iff.mp setup
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp setup
    cases eq
    have words := installed_words (dirty := dirty) (sel := sel) (expected := expected)
      (program := program) (jobs := jobs) (image := image) (payload := payload)
    exact ⟨input.bounded,words.1,words.2.2.1,valid.1.1.1.2.2.2.1⟩

/-- A decoded suffix at the next unvisited kind cell. Addresses are
measured in the original host memory, not in scratch or in a guest reply. -/
structure Stream (h : RAM) (a n : Nat) (js : List Job) : Prop where
  layout : Layout h
  lo : h 12000 ≤ a
  bytes : At h a (wire js)
  span : a + (wire js).length = h 12001
  total : n + count js = h 12004
  order : ordered js = true
  valid : js.all (Job.valid (large (h 12012))) = true

theorem Stream.initial (layout : Layout h) (input : Input h m) :
    Stream h (h 12000) 0 m.jobs := by
  obtain ⟨sum,order,valid⟩ := input.jobs
  refine ⟨layout,Nat.le_refl _,?_,?_,(Nat.zero_add _).trans sum,order,valid⟩
  · rw [← input.unpack.2]; exact read_at
  · rw [← input.unpack.2,jobBytes,read_length]
    exact Nat.add_sub_of_le (of_decide_eq_true layout.bounded).1

theorem nextAt_eq : nextAt a j = a + (wire [j]).length := by
  simp only [nextAt,stopAt,textAt,wire_cons,wire_nil,List.length_append,List.length_cons,List.length_nil]
  omega

/-- The term-last test follows from the same ordered suffix that supplies
all the remaining job bytes. An empty suffix fixes both terminal counters. -/
theorem Stream.cut (src : Stream h a n (j :: js)) :
    Context h j a n ∧ Stream h (nextAt a j) (n + j.names.length) js := by
  obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp src.valid
  have wire_eq : wire (j :: js) = wire [j] ++ wire js := wire_append (xs := [j])
  have bytes := src.bytes
  have span := src.span
  have total := src.total
  rw [wire_eq,At_append,← nextAt_eq] at bytes
  rw [wire_eq,List.length_append,← Nat.add_assoc,← nextAt_eq] at span
  rw [count_cons,← Nat.add_assoc] at total
  have lo := src.lo
  refine ⟨⟨src.layout,valid,lo,by omega,?_,by omega,?_⟩,
    src.layout,?_,bytes.2,span,total,(Bool.and_eq_true_iff.mp src.order).2,more⟩
  · intro kind
    rw [term_last (front := []) kind src.order] at span
    exact span
  · rw [wire_cons,wire_nil] at bytes
    exact bytes.1
  · rw [nextAt_eq]; omega

end FormLang.Stage2.HostedProof
