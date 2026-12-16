import FormLang.Stage2.ProofDriverWire

/-! `compile.form`: the counted handoff to slot 21. Start with a module
output slice and the already chosen ISA and payload spans. This models the
`jobs`/`find_end`/`save_job` copy and `verify` argument layout, *not* the
choice to reach `verify`, compiler, candidate checks or sealed-mode policy.
Preexisting status, output fragments and scratch can all be dirty. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs SelfHost SelfHost.Stage1

/-- `kind == 5` is the sealed, small-profile request. -/
def selector (kind : Nat) := if kind = 5 then 131072 else 524288

theorem selector_iff {kind : Nat} : large (selector kind) = true ↔ kind ≠ 5 := by
  unfold selector
  split <;> simp_all [large]

/-- ISA and payload are the actual chosen spans, not quantities computed
by a proof checker. The preceding 5120 ELF cells belong to the caller. -/
def install (dirty : RAM) (sel expected : Nat) (program jobs image payload : Cells) : RAM :=
  let h := write dirty 12000 [1000000,1000000+jobs.length,2100000,image.length,expected]
  let h := write h 12012 [sel,program.length,payload.length]
  let h := write h 800000 program
  let h := write h 1000000 jobs
  let h := write h 2100000 image
  write h 3705120 payload

/-- Slot 16 has returned `raw` and the declared count. No jobs are
reconstructed from a plan, and the caller does not parse any proof text. -/
def prepare (dirty : RAM) (sel expected : Nat) (raw image payload : Cells) : Option RAM := do
  guard (2 ≤ raw.length ∧ raw.length ≤ 1048576 ∧ expected ≤ 131072)
  let lang :: tail := raw | none
  guard (1 ≤ lang ∧ lang ≤ 2)
  let (program,jobs) ← cut 131073 tail
  guard (program.all (· ≤ 255) && jobs.all (· ≤ 127))
  return install dirty sel expected program jobs image payload

variable {dirty : RAM} {sel expected : Nat} {raw program jobs image payload : Cells} {m : Module}

/-- The actual header is written before the call. Neither [12005] nor
any stale error slot is used to infer the arguments. -/
theorem installed_words :
    let h := install dirty sel expected program jobs image payload
    h 12000 = 1000000 ∧ h 12001 = 1000000 + jobs.length ∧ h 12002 = 2100000 ∧
    h 12003 = image.length ∧ h 12004 = expected ∧ h 12012 = sel ∧
    h 12013 = program.length ∧ h 12014 = payload.length := by
  intro h
  have first : At h 12000 [1000000,1000000+jobs.length,2100000,image.length,expected] := by
    unfold h install
    repeat' first | exact write_at | apply write_preserves _ (.inl (by simp))
  have last : At h 12012 [sel,program.length,payload.length] := by
    unfold h install
    repeat' first | exact write_at | apply write_preserves _ (.inl (by simp))
  simp only [At_cons,At_nil,and_true] at first last
  exact ⟨first.1,first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2,last⟩

theorem installed_data (srcCap : program.length ≤ 131072) (jobCap : jobs.length ≤ 1048576)
    (imaCap : image.length ≤ 524288) :
    let h := install dirty sel expected program jobs image payload
    snapshot h = ⟨image,program,payload⟩ ∧ jobBytes h = jobs := by
  intro h
  have source : At h 800000 program := by
    unfold h install
    repeat' first | exact write_at | apply write_preserves _ (.inl (by omega))
  have body : At h 1000000 jobs := by
    unfold h install
    repeat' first | exact write_at | apply write_preserves _ (.inl (by omega))
  have isa : At h 2100000 image := write_preserves write_at (.inl (by omega))
  have elf : At h 3705120 payload := write_at
  obtain ⟨a,b,c,d,_,_,s,t⟩ := installed_words (dirty := dirty) (sel := sel)
    (expected := expected) (program := program) (jobs := jobs) (image := image) (payload := payload)
  unfold snapshot jobBytes
  change (TermQuote.Snapshot.mk (read h (h 12002) (h 12003)) (read h 800000 (h 12013))
    (read h 3705120 (h 12014))) = _ ∧ _
  rw [show h 12002 = _ from c,show h 12003 = _ from d,show h 12013 = _ from s,
    show h 12014 = _ from t,show h 12000 = _ from a,show h 12001 = _ from b,
    Nat.add_sub_cancel_left,read_eq source,read_eq body,read_eq isa,read_eq elf]
  exact ⟨rfl,rfl⟩

/-- In particular both profiles, an empty stream and a final term job
with many names all use the same bounded byte copy and the same layout. -/
theorem prepare_decode (dirty : RAM) (decoded : decode (large sel) expected raw = some m)
    (imageBound : image.length ≤ 524288) (payloadBound : payload.length ≤ 241664) :
    ∃ h, prepare dirty sel expected raw image payload = some h ∧ Input h m ∧
      h 12012 = sel ∧ h 12004 = expected ∧ snapshot h = ⟨image,m.program,payload⟩ := by
  obtain ⟨valid,rfl⟩ := decode_iff.mp decoded
  have pass := valid
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨lang,srcCap,len,countCap,_⟩,ascii⟩,all⟩,_⟩ := pass
  have wordCount : m.bytes.length = m.program.length + (wire m.jobs).length + 2 := by
    rw [bytes,List.length_cons,List.length_append,List.length_cons]; omega
  have bound : (wire m.jobs).length ≤ 1048576 := by omega
  have clean : 0 ∉ m.program := fun h => by
    have := List.all_eq_true.mp ascii 0 h
    contradiction
  have split : cut 131073 (m.program ++ 0 :: wire m.jobs) = some (m.program,wire m.jobs) :=
    cut_iff.mpr ⟨rfl,clean,Nat.lt_succ_of_le srcCap⟩
  have src255 : ∀ c ∈ m.program, c ≤ 255 :=
    fun c hc => (of_decide_eq_true (List.all_eq_true.mp ascii c hc)).2
  have jobs127 := wire_ascii all
  let h := install dirty sel expected m.program (wire m.jobs) image payload
  have positions : h 12000 = 1000000 ∧ h 12001 = 1000000 + (wire m.jobs).length ∧ h 12002 = 2100000 ∧
      h 12003 = image.length ∧ h 12004 = expected ∧ h 12012 = sel ∧
      h 12013 = m.program.length ∧ h 12014 = payload.length := installed_words
  obtain ⟨a,b,c,d,e,f,s,t⟩ := positions
  have data : snapshot h = ⟨image,m.program,payload⟩ ∧ jobBytes h = wire m.jobs :=
    installed_data srcCap bound imageBound
  refine ⟨h,?_,⟨?_,?_,?_⟩,f,e,data.1⟩
  · have guards : 2 ≤ m.bytes.length ∧ m.bytes.length ≤ 1048576 ∧ expected ≤ 131072 := by omega
    have tag : 1 ≤ m.language ∧ m.language ≤ 2 := by omega
    unfold prepare
    rw [guard,ite_eq_left guards,bytes]
    simp [guard,tag,split,h]
    rw [ite_eq_left (And.intro src255 jobs127)]
    rfl
  · rw [header,a,b,c,d,s,t,decide_eq_true_eq]
    omega
  · rw [data.1]; exact clean
  · rw [data.1,data.2,e,f]
    exact decode_iff.mpr ⟨valid,bytes.symm⟩

end FormLang.Stage2.ProofDriver
