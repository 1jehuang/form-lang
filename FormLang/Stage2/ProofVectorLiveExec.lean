import FormLang.Stage2.ProofVectorLiveUnit
import FormLang.Stage2.ProofVectorLiveScalar
import FormLang.Stage2.ProofVectorLiveRegisters

/-! All decoded mixed operations in one live memory. Availability of a
word, alignment, aliasing and configuration are tested by the semantics,
not by additional simulation premises. These are normal steps only. -/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Regs Lane Reg Vec)
open Simd.VectorPatch (Machine Env Op)
open Simd.VectorMixed (execute)
open Boot (Input Start)
variable {file isa : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {e : Env}
  {i j k n : Nat} {c u b : CPU} {op : Op} {v : Machine} {p : NamedVector.Program}

private theorem cases_memory (op : Op) : memory op = false ∨ (∃ r a, op = .rv (.ld r a)) ∨
    (∃ r a, op = .rv (.sd r a)) ∨ ∃ st r a, op = .unit64 st r a := by
  cases op with
  | rv i =>
    cases i with
    | ld r a => exact .inr (.inl ⟨r,a,rfl⟩)
    | sd r a => exact .inr (.inr (.inl ⟨r,a,rfl⟩))
    | _ => exact .inl rfl
  | unit64 st r a => exact .inr (.inr (.inr ⟨st,r,a,rfl⟩))
  | _ => exact .inl rfl

theorem Exec.project (start : Start file d t) (image : Resident file c.ram)
    (step : Exec d t e op i c j u) :
    execute e i (c.project d) op = some (j,u.project d) ∧ Resident file u.ram := by
  rcases cases_memory op with reg | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · obtain ⟨ok,same⟩ := registers_project reg step
    exact ⟨ok,by rwa [same]⟩
  · exact ld_project start image step
  · exact sd_project start image step
  · exact unit_project start image step

theorem Exec.lift (start : Start file d t) (image : Resident file c.ram)
    (step : execute e i (c.project d) op = some (j,v)) :
    ∃ u, Exec d t e op i c j u ∧ u.project d = v := by
  rcases cases_memory op with reg | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · exact registers_lift reg step
  · exact ld_lift start image step
  · exact sd_lift start image step
  · exact unit_lift start image step

theorem Exec.none_iff (start : Start file d t) (image : Resident file c.ram) :
    execute e i (c.project d) op = none ↔ ∀ j u, ¬ Exec d t e op i c j u := by
  refine ⟨fun none j u live => ?_,fun no => ?_⟩
  · cases none.symm.trans (live.project start image).1
  cases next : execute e i (c.project d) op with
  | none => rfl
  | some step =>
    obtain ⟨j,v⟩ := step
    obtain ⟨u,h,_⟩ := Exec.lift start image next
    exact (no j u h).elim

private theorem same_access {m va a b} (l : Access d t m va a) (r : Access d t m va b) : a = b :=
  Option.some.inj (l.1.2.2.symm.trans r.1.2.2)

private theorem same_scalar {st r a} (l : Scalar d t st r a c u) (right : Scalar d t st r a c b) :
    u = b := by
  obtain ⟨_,x,rfl⟩ := l
  obtain ⟨_,y,rfl⟩ := right
  cases same_access x y
  rfl

theorem Exec.unique (l : Exec d t e op i c j u) (r : Exec d t e op i c k b) : j = k ∧ u = b := by
  rcases cases_memory op with reg | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · have left := registers_project reg l
    have right := registers_project reg r
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj (left.1.symm.trans right.1))
    have ram := left.2.trans right.2.symm
    exact ⟨rfl,by cases u; cases b; simp only [CPU.project,CPU.machine,Machine.mk.injEq,
      Simd.State.mk.injEq] at eq; simp only [CPU.mk.injEq]; exact ⟨eq.1,eq.2.1,eq.2.2.1,ram⟩⟩
  · exact ⟨l.1.trans r.1.symm,same_scalar l.2 r.2⟩
  · exact ⟨l.1.trans r.1.symm,same_scalar l.2 r.2⟩
  · obtain ⟨rfl,_,_,p,x,rfl⟩ := l
    obtain ⟨rfl,_,_,q,y,rfl⟩ := r
    have eq : p = q := funext fun a => same_access (x a) (y a)
    rw [eq]; exact ⟨rfl,rfl⟩

end FormLang.Stage2.ProofVector.Live
