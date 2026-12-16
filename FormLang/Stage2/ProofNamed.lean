import FormLang.Stage2.ProofScalar

/-! Named scalar programs, including forward and backward labels. The
source paths have natural-number semantics. The RV64 relation is conditional
on reachable arithmetic safety and mapped data, not on a particular path
terminating; affine statements have separate wrapping semantics. -/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun ProofSource

variable {q : NamedControl.Program} {src : List Nat} {file : Artifact.Bytes}

/-- There is no inline-assembly side condition at this source interface.
The two-instruction conditional gate and the relocated jump are both bounded. -/
theorem named_block (h : NamedControl.Admitted src q) : BlockWF q.code := by
  intro k i s read
  rw [Isa.fetch] at read
  split at read <;> try contradiction
  rename_i nonneg
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
  have row := NamedControl.row_ok h.lowered k.toNat lt
  rw [eq] at row
  cases i with
  | basic b => simp only [stepI]; omega
  | jmp d => simp only [NamedControl.RowOK] at row; simp only [stepI]; omega
  | bz r d =>
    simp only [NamedControl.RowOK] at row
    simp only [stepI]
    split <;> omega

/-- Each source termination realizes the observable register homes and RAM
of the live ELF. Conversely, an arbitrary cold trace ending at ECALL,
even without accepted MMIO, gives a terminating source path. -/
structure NamedApplication (q : NamedControl.Program) (file : Artifact.Bytes) : Prop where
  forward : ∀ {text m b c}, (∀ x ∈ text, x < 2^64) → Corresponds m (initialTarget text) →
    ReachableSafe q.code Resource.memoryEnd 0 (initialForm text) →
    AvoidsUART q.code (initialForm text) →
    NamedControl.Path q.body q.body (NamedScalar.view q.names.length (initialForm text)) [] b c →
    ∃ u v ram n, NamedScalar.view q.names.length u = b ∧
      SRun q.code Resource.memoryEnd 0 (initialForm text) q.code.length u c n ∧
      Observes u v ram ∧ ∀ counter world, Reliable world → ∃ final,
        Live world file text m counter (start q.code q.code.length) n v ram final ∧ Observes u v final
  backward : ∀ {text m counter pc n v ram final route}, (∀ x ∈ text, x < 2^64) →
    Corresponds m (initialTarget text) → ReachableSafe q.code Resource.memoryEnd 0 (initialForm text) →
    AvoidsUART q.code (initialForm text) → Trace route file text m counter pc n v ram final →
    pc = start q.code q.code.length ∧ ∃ u c,
      NamedControl.Path q.body q.body (NamedScalar.view q.names.length (initialForm text)) []
        (NamedScalar.view q.names.length u) c ∧
      SRun q.code Resource.memoryEnd 0 (initialForm text) q.code.length u c n ∧ Observes u v final

theorem named_correct (h : NamedControl.Admitted src q)
    (app : Application (.asm q.code) file) (runs : Runnable (.asm q.code) file) :
    NamedApplication q file := by
  constructor
  · intro text m b c small init safe guard path
    obtain ⟨u,exec,same⟩ := NamedControl.lower_correct h.lowered path
    obtain ⟨v,ram,n,trace⟩ := runs small init safe guard (.asm exec)
    exact ⟨u,v,ram,n,same,trace⟩
  · intro text m counter pc n v ram final route small init safe guard trace
    obtain ⟨pcEq,u,c,ev,path,out⟩ :=
      app.reflect_trace (named_block h) small init safe guard trace
    cases ev with
    | asm steps => exact ⟨pcEq,u,c,NamedControl.lower_sound h.lowered steps,path,out⟩

variable {p : Plan} {files : Files}

/-- A named build needs only the source-level conditions. Sys parse,
label well-formedness, lowering success, size and ELF equality all follow. -/
theorem named_build {world} (input : From true files p) (lang : p.source.language = 2)
    (h : NamedControl.Admitted p.source.program q) (counter : Nat) (hw : Reliable world) :
    let cs := NamedScalar.sysA q.code
    ∃ xs data img v n b final, lowerA q.code = .ok xs ∧ Artifact.codes data = cs ∧
      CompilerRun img data v n ∧ Live world (elf img).data.toList cs
        (snapshot (Artifact.framed data)) counter 5554 n v b final ∧ Corresponds final v ∧
      ∀ t dir req, Outcome true files p (.asm q.code) xs (ramCells final) cs.length t dir req ∧
        ((publish true files t dir req (ramCells final) cs.length).1 = true →
          ∃ bytes, (publish true files t dir req (ramCells final) cs.length).2 req.name = some bytes ∧
            verify files t bytes = true ∧ NamedApplication q bytes) := by
  obtain ⟨xs,lower,_,size⟩ := NamedControl.native_bound h.lowered
  have selected := Selected.named (p := p) lang h.1 h.lowered h.2.output
  have parse := NamedScalar.parse_sysA q.code
  have fit := NamedControl.sysA_words h.lowered
  obtain ⟨data,img,v,n,b,final,codes,run,live,rel,_,post⟩ :=
    execute (xs := xs) input selected parse fit lower size counter hw
  refine ⟨xs,data,img,v,n,b,final,lower,codes,run,live,rel,?_⟩
  intro t dir req
  have result := post t dir req
  refine ⟨result,fun installed => ?_⟩
  obtain ⟨bytes,atName,same,_,_,app,runs⟩ := result.consume installed
  exact ⟨bytes,atName,verify_iff.mpr ⟨p,_,_,xs,input,selected,fit,parse,lower,size,
    (result.success.mp installed).1,same.symm⟩,named_correct h app runs⟩

end FormLang.Stage2.ProofGate
