import FormLang.Stage2.HostedCompileCompiled
import FormLang.Stage2.HostedCompileSimdVector
import FormLang.Stage2.HostedCompileSimdPending
import FormLang.Stage2.HostedCompileCandidate
import FormLang.Stage2.HostedCompileCandidateLayout
import FormLang.Stage2.ProofExecution

/-!
# Compiler streams on the return paths of slot 23

Use the shared guest projections, including the table endpoint, to identify
the caller's copies with the generated program. A missing ELF cannot reach
either the vector service or the proof gate, even if the backend leaves a
valid ISA or the returned ISA cursor is not aligned.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)
open LinuxSeed (verify)
open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}
open ProofSource (Plan)
open ProofGate (From Files)

variable {files : Files} {p : Plan} {u : St}
open NativeBootstrap (Recorded Commit compilerImage Builds isaSnapshot)
open NativePublication (formOK elfOK narrowOK)
open Backend.Rv64 (RInstr)

variable {ast : Isa.Stmt} {rv : List RInstr}

/-- At the start of the candidate loops. The payload is the exact application
part of the same byte string, not a second result supplied to the driver. -/
structure Product (p : Plan) (s : St) (snap : TermQuote.Snapshot) (file : Artifact.Bytes) : Prop where
  input : Candidate.Input s
  pending : Pending p s.mem
  valid : Candidate.Valid s
  snapshot : packet p s = snap
  bytes : Backend.Rv64.words32 (Candidate.elf s) = file

namespace Compiled
variable (c : Compiled p ws cs s g)
include c

theorem scalar (src : From true files p) (none : ws = []) (build : Builds cs ast rv) :
    Run B.compiled s B.final_image (Simd.scalar s) [] ∧
    Product p (Simd.scalar s) (ProofGate.expected p ast rv) (compilerImage rv).data.toList := by
  obtain ⟨record,commit⟩ := c.decision.result build
  obtain ⟨form,align⟩ := Simd.form_of_guest c.guest (by rw [c.n]; exact commit.valid.1)
  have zero : s.mem 8500000 = 0 := by rw [c.split,none]; rfl
  obtain ⟨valid,_,payload,file⟩ := Simd.candidate_guest (Simd.scalar_guest c.guest) (c.decision.candidate build)
  have bound := form.bound
  have cap := c.input.bound
  refine ⟨Simd.scalar_run c.input form zero,Simd.scalar_input c.input form c.ext align,
    Simd.scalar_pending src c.pending,valid,?_,file⟩
  rw [packet,Simd.scalar_image c.input,Simd.rows_eq c.guest (by omega),payload]
  exact ProofGate.emitted record commit build.lower build.size

theorem frontend (bad : ¬ NativeBootstrap.Admitted cs) :
    Run B.compiled s B.halt (Simd.stopped s) [] ∧ (Simd.stopped s).mem 75 = 36 := by
  have zero : s.mem 18874367 = 0 :=
    (c.guest 2097151 (by decide)).trans (c.decision.cleared bad)
  have invalid : ¬ Simd.FormOK s := fun h => (by have := h.floor; omega)
  exact ⟨Simd.rejected c.input (fun h => invalid h.toFormOK) (fun h => invalid h.1),
    (Simd.stopped_status s).trans (ite_eq_left (.inl (by omega)))⟩

private theorem skew (good : Simd.FormOK s) (align : ¬ 4 ∣ Simd.width s) :
    ∃ t, Run B.final_image (Simd.scalar s) B.halt t [] ∧ Resolve.Arguments s t ∧ t.mem 75 = 36 := by
  have base : (Simd.scalar s).regs R.image = 18874368 :=
    (Simd.scalar_regs s _ (by decide)).trans c.input.image
  have bound : (Simd.scalar s).regs R.w ≤ 524288 := by
    rw [Simd.scalar_width]
    have := good.bound; have := c.input.bound; omega
  obtain ⟨k,_,_,_,run⟩ := Candidate.unaligned (.inl base) bound (by rwa [Simd.scalar_width])
  have frame := Candidate.isa_frame (Simd.scalar s) k 75 (by decide) (.inl (by decide))
  refine ⟨_,run,?_,frame.trans (show (Simd.scalar s).mem 75 = 36 from rfl)⟩
  intro i cell
  unfold Resolve.DriverWord at cell
  exact (Candidate.isa_frame (Simd.scalar s) k i (by omega) (.inl (by omega))).trans
    (Simd.scalar_frame s i (by omega))

theorem failure_framed (bad : ¬ NativeBootstrap.Compiles cs) :
    ∃ t, Run B.compiled s B.halt t [] ∧ Resolve.Arguments s t ∧
      (t.mem 75 = 36 ∨ t.mem 75 = 37 ∨ t.mem 75 = 99) := by
  have zero : s.mem 22020095 = 0 := (c.guest 5242879 (by decide)).trans (c.decision.refused bad)
  have off : ¬ Simd.Ready s := fun h => (by have := h.elf; omega)
  by_cases raw : Simd.FormOK s ∧ s.mem 8500000 = 0
  · have path := Simd.scalar_run c.input raw.1 raw.2
    by_cases align : 4 ∣ Simd.width s
    · have input := Simd.scalar_input c.input raw.1 c.ext align
      have endEq := (Simd.scalar_frame s 22020095 (by decide)).trans zero
      obtain ⟨_,run,stop⟩ := Candidate.failure input (fun ok => by have := ok.1; omega)
      refine ⟨_,Run.thenSilent path run,?_,.inr (.inl stop.status)⟩
      intro i cell
      unfold Resolve.DriverWord at cell
      exact (stop.low (by omega) (by omega) (by omega)).trans (Simd.scalar_frame s i (by omega))
    obtain ⟨_,run,keep,status⟩ := c.skew raw.1 align
    exact ⟨_,Run.thenSilent path run,keep,.inl status⟩
  refine ⟨_,Simd.rejected c.input off raw,?_,?_⟩
  · intro i cell
    unfold Resolve.DriverWord at cell
    exact Simd.stopped_frame s i (by omega) (by omega)
  rw [Simd.stopped_status]
  split
  · exact .inl rfl
  · exact .inr (.inr rfl)

theorem failure (bad : ¬ NativeBootstrap.Compiles cs) :
    ∃ t, Run B.compiled s B.halt t [] ∧ (t.mem 75 = 36 ∨ t.mem 75 = 37 ∨ t.mem 75 = 99) := by
  obtain ⟨t,path,_,status⟩ := c.failure_framed bad
  exact ⟨t,path,status⟩

end Compiled
end FormLang.Stage2.HostedCompile
