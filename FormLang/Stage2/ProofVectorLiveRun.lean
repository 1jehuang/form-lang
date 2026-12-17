import FormLang.Stage2.ProofVectorLiveExec
import FormLang.Stage2.ProofVectorLiveFetch
import FormLang.Stage2.ProofVectorLivePC

/-!
# One execution of the installed mixed image from the boot return

Transfer every prefix in both directions without replacing RAM between
steps. Read the next word from the final physical memory even when no
instruction can retire. ScalarRAM is needed to exclude execution beyond
the static model in the reverse direction, not for forward transfer.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Regs Lane Reg Vec)
open Simd.VectorPatch (Machine Env Op)
open Simd.VectorMixed (execute)
open Boot (Input Start)
open Simd.VectorMixed (Path ScalarRAM unpack native observe Unbounded)
open Boot (Launch code bytes)
variable {file isa : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {e : Env}
  {i j k n : Nat} {c u b : CPU} {op : Op} {v : Machine} {p : NamedVector.Program}

abbrev Prefix (d : Input) (t : NativeBootStub.State) (e : Env) := Run d t e 0 (CPU.initial d t)

theorem Run.unique (l : Run d t e i c j u n) (r : Run d t e i c k b n) : j = k ∧ u = b := by
  induction l with
  | refl => cases r; exact ⟨rfl,rfl⟩
  | step word step _ ih =>
    cases r with
    | step hit op tail =>
      cases Option.some.inj (word.symm.trans hit)
      obtain ⟨rfl,rfl⟩ := step.unique op
      exact ih tail

theorem Run.resident (run : Run d t e i c j u n) (start : Start file d t)
    (image : Resident file c.ram) : Resident file u.ram := by
  induction run with
  | refl => exact image
  | step _ step _ ih => exact ih (step.project start image).2

private theorem lift_from (launch : Start file d t) (image : Resident file c.ram)
    (path : Path (native e (code file (bytes t))) i (c.project d) j v n) :
    ∃ u, Run d t e i c j u n ∧ u.project d = v := by
  generalize initial : c.project d = x at path
  induction path generalizing c with
  | refl => exact ⟨_,.refl,initial⟩
  | step first _ ih =>
    rw [native,←initial] at first
    obtain ⟨op,hit,exec⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_,step,same⟩ := Exec.lift launch image exec
    obtain ⟨u,rest,eq⟩ := ih (step.project launch image).2 same
    exact ⟨u,.step (fetch_eq launch image hit) step rest,eq⟩

/-- Every successful mixed prefix costs the identical number of completed
instructions on current RAM, including branches inside a vector patch. -/
theorem lift (launch : Start file d t)
    (path : Path (native e (code file (bytes t))) 0 (d.project t) i v n) :
    ∃ u, Prefix d t e i u n ∧ u.project d = v :=
  lift_from (c := CPU.initial d t) launch launch.resident path

private theorem extend {m : Nat} (launch : Launch p isa file d t)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) (image : Resident file c.ram)
    (path : Path (native e (code file (bytes t))) 0 (d.project t) i (c.project d) m)
    (run : Run d t e i c j u n) :
    Path (native e (code file (bytes t))) 0 (d.project t) j (u.project d) (m+n) := by
  induction run generalizing m with
  | refl => exact path
  | step word op _ ih =>
    obtain ⟨_,hit⟩ := reachable launch safe path
    cases Option.some.inj ((fetch_eq launch.toStart image hit).symm.trans word)
    obtain ⟨exec,keep⟩ := op.project launch.toStart image
    rw [← Nat.add_assoc, Nat.add_right_comm m _ 1]
    exact ih keep (path.trans (.step (by rw [native,hit,Option.bind_some]; exact exec) .refl))

theorem project (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (run : Prefix d t e i u n) :
    Path (native e (code file (bytes t))) 0 (d.project t) i (u.project d) n := by
  have path := extend launch safe (c := CPU.initial d t) launch.resident .refl run
  rwa [Nat.zero_add] at path

theorem prefix_iff (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source) :
    (∃ u, Prefix d t e i u n ∧ u.project d = v) ↔
      Path (native e (code file (bytes t))) 0 (d.project t) i v n := by
  refine ⟨?_,lift launch.toStart⟩
  rintro ⟨u,run,rfl⟩
  exact project launch safe run

/-- The live PC is always a fetched instruction, never a hole. Retain all
four code translations, not just the existence of some decoded word. -/
theorem next (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (run : Prefix d t e i u n) :
    Resident file u.ram ∧ ∃ w op, Fetched t u.ram i w op ∧
      Simd.VectorMixed.fetch (code file (bytes t)) i = some op := by
  have image := run.resident launch.toStart launch.resident
  obtain ⟨op,hit⟩ := reachable launch safe (project launch safe run)
  obtain ⟨w,f⟩ := fetched launch.toStart image hit
  exact ⟨image,w,op,f,hit⟩

end FormLang.Stage2.ProofVector.Live
