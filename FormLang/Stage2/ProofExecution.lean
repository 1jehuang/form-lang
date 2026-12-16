import FormLang.Stage2.ProofDelivery
import FormLang.Stage2.NamedControlParse
import FormLang.Stage2.NamedControlLower
import FormLang.Stage2.NamedScalar

/-!
One live compiler run serves all three proof modes and the consumer. The
compiler input is the Sys buffer after module splitting and named assembly.
The source field of the quotation, in contrast, is the normalized root
program *before* assembly. No guest success flag authenticates a proof.
-/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap ProofSource NativePhysical NativeTrapRun
open HostFile (Directory Request)
open TermQuote (Snapshot)

variable {large : Bool} {p : Plan} {files : Files} {t : Transcript} {m : Nat → Nat} {size : Nat}
  {dir : Directory} {req : Request} {ast : Stmt} {xs : List RInstr}

def expected (p : Plan) (ast : Stmt) (xs : List RInstr) : Snapshot :=
  ⟨assemble (compile ast),p.source.program,xs.map RInstr.encode⟩

/-- This statement is uniform in the caller's optional reference, access
policy, stage observations, directory and all proof frame data. -/
structure Outcome (large : Bool) (files : Files) (p : Plan) (ast : Stmt) (xs : List RInstr)
    (m : Nat → Nat) (size : Nat) (t : Transcript) (dir : Directory) (req : Request) : Prop where
  same : view p m = expected p ast xs
  candidate : HostFile.candidate m size = some (compilerImage xs).data.toList
  success : (publish large files t dir req m size).1 = true ↔
    Passed large p (expected p ast xs) t ∧ HostFile.Accepted dir req (compilerImage xs).data.toList
  denied : ¬Passed large p (expected p ast xs) t → publish large files t dir req m size = (false,dir)
  entry : (publish large files t dir req m size).2 req.name =
    if (publish large files t dir req m size).1 then some (compilerImage xs).data.toList else dir req.name
  consume : (publish large files t dir req m size).1 = true →
    ∃ file, (publish large files t dir req m size).2 req.name = some file ∧
      file = (compilerImage xs).data.toList ∧
      TermQuote.fields (view p m) 2 = Artifact.codes (file.drop 0x5000) ∧
      payloadWords file = some (view p m).payload ∧ Application ast file ∧ Runnable ast file

theorem outcome (src : From large files p) (records : Recorded (compile ast) m)
    (posted : Commit m size (compilerImage xs).data.toList)
    (lower : lowerA (compile ast) = .ok xs) (fits : xs.length * 4 ≤ 0xec000) :
    Outcome large files p ast xs m size t dir req := by
  have same : view p m = expected p ast xs := emitted records posted lower fits
  have cand := HostFile.candidate_exact.mpr posted.valid
  have out := posted.valid.2.2.2
  have entry : (publish large files t dir req m size).2 req.name =
      if (publish large files t dir req m size).1 then some (compilerImage xs).data.toList else dir req.name := by
    rw [published,out]
  refine ⟨same,cand,?_,?_,entry,?_⟩
  · rw [success,out,and_iff_right cand]
    constructor
    · rintro ⟨⟨q,h,pass⟩,service⟩
      cases src.unique h
      exact ⟨same ▸ pass,service⟩
    · rintro ⟨pass,service⟩
      exact ⟨⟨p,src,same.symm ▸ pass⟩,service⟩
  · intro bad
    apply before_stage
    intro q h
    cases src.unique h
    rwa [same]
  · intro yes
    have app := application_correct lower fits
    refine ⟨_,entry.trans (ite_eq_left yes),rfl,(payload cand).2.1,?_,app,app.live (image_fits fits)⟩
    rw [same,reload lower fits]
    rfl

/-- Only the root bytes or the exact Sys A encoding of those bytes can
reach the scalar compiler. Nonempty code is required for an ELF build. -/
inductive Selected (p : Plan) : List Nat → Prop where
  | sys : p.source.language = 1 → p.source.program ≠ [] → Selected p p.source.program
  | named {q : NamedControl.Program} {code : List Instr} :
      p.source.language = 2 → NamedControl.Parsed p.source.program q →
      NamedControl.lower q.body = some code → (NamedScalar.sysA code).length ≤ Resource.maxText →
      Selected p (NamedScalar.sysA code)

variable {cs : List Nat}

theorem Selected.framed (input : Selected p cs) (src : From large files p) :
    ∃ data frame, Artifact.codes data = cs ∧ Artifact.input data = some frame := by
  cases input with
  | named _ _ _ bound => exact NamedScalar.framed bound
  | sys _ nonempty =>
    obtain ⟨_,ok⟩ := src
    have valid := ok.valid
    simp only [ProofJobs.Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    have cap : p.source.program.length ≤ Resource.maxText := valid.1.1.1.2.1
    have bound : ∀ c ∈ p.source.program, 1 ≤ c ∧ c ≤ 255 := by
      simpa only [Plan.emit,List.all_eq_true,decide_eq_true_eq] using valid.1.1.2
    let data := p.source.program.map Nat.toUInt8
    have codes : Artifact.codes data = p.source.program := by
      simp only [Artifact.codes, data, List.map_map]
      refine Eq.trans (b := p.source.program.map id) ?_ (List.map_id _)
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp_apply,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bound c hc).2)]
      rfl
    refine ⟨data,Artifact.framed data,codes,?_⟩
    rw [Artifact.input,ite_eq_left]
    have len : data.length = p.source.program.length := List.length_map Nat.toUInt8
    rw [len]
    refine ⟨List.length_pos_iff.mpr nonempty,cap,?_⟩
    intro zero
    have bad : 0 ∈ p.source.program := codes ▸ (List.mem_map_of_mem (f := UInt8.toNat) zero)
    exact Nat.not_succ_le_zero 0 (bound 0 bad).1

/-- `final` is physical RAM *after* the compiler monitor. Neither compiler
address safety nor output bytes, status, cursor, proof verdict or compiler
termination are premises. The ordinary scalar lowering must fit the ELF. -/
theorem execute {world} (src : From large files p) (input : Selected p cs)
    (parse : Front.parse cs = some ast) (fit : Validated.WordsFit cs)
    (lower : lowerA (compile ast) = .ok xs) (fits : xs.length * 4 ≤ 0xec000)
    (counter : Nat) (hw : Reliable world) :
    ∃ data img v n b final, Artifact.codes data = cs ∧ CompilerRun img data v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed data))
        counter 5554 n v b final ∧ Corresponds final v ∧
      NativeFileProtocol.extract (ramCells final) cs.length = some (compilerImage xs).data.toList ∧
      ∀ t dir req, Outcome large files p ast xs (ramCells final) cs.length t dir req := by
  obtain ⟨data,frame,rfl,span⟩ := input.framed src
  obtain ⟨img,v,n,run,recorded,committed,_⟩ := compile_dual span parse fit lower fits
  obtain ⟨b,final,live,related⟩ := run.live counter hw
  have posted := committed.ram related
  rw [show (Artifact.codes data).length = data.length from List.length_map UInt8.toNat]
  exact ⟨data,img,v,n,b,final,rfl,run,live,related,posted.extract,
    fun _ _ _ => outcome src (recorded.ram related) posted lower fits⟩

theorem cleared (zero : m LENW = 0) : publish large files t dir req m size = (false, dir) := by
  have none : HostFile.candidate m size = none := by
    cases eq : HostFile.candidate m size with
    | none => rfl
    | some file =>
      have lo : 2097152 ≤ m LENW := (HostFile.candidate_exact.mp eq).1.1
      omega
  have stop : HostFile.install dir req m size = (false,dir) := by rw [HostFile.install,none]
  unfold publish
  split
  · rfl
  · split <;> simp only [stop]

/-- Even if the host is offered a transcript from another successful run,
the rejected compiler input cannot be revived after the trap. -/
theorem reject {world} (src : From large files p) (input : Selected p cs)
    (bad : ¬NativeBootstrap.Admitted cs) (counter : Nat) (hw : Reliable world) :
    ∃ data img v n b final, Artifact.codes data = cs ∧ CompilerRun img data v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed data))
        counter 5554 n v b final ∧ ramCells final LENW = 0 ∧
      ramCells final (NativeElf.base-1) = 0 ∧
      ∀ t dir req, publish large files t dir req (ramCells final) cs.length = (false,dir) := by
  obtain ⟨data,frame,rfl,span⟩ := input.framed src
  obtain ⟨img,v,n,run,first,last,_⟩ := reject_delivered span bad
  obtain ⟨b,final,live,rel⟩ := run.live counter hw
  have zero : ramCells final LENW = 0 := (rel LENW (by unfold NativeMapping.Mapped; decide)).trans first
  exact ⟨data,img,v,n,b,final,rfl,run,live,zero,(rel _ (by unfold NativeMapping.Mapped; decide)).trans last,
    fun _ _ _ => cleared zero⟩

end FormLang.Stage2.ProofGate
