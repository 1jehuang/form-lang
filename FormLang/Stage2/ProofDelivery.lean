import FormLang.Stage2.ProofGate
import FormLang.Stage2.NativeTrapRun
import FormLang.Stage2.TermSourceQuote

/-! The hosted scalar ELF path. The proof replay sees the program bytes,
actual Form cursor and *the same* ELF candidate as the file service. Only
cells after the five-page prefix are quoted. Even for arbitrary bad RAM a
failed replay cannot request staging. Successful compilation is proved
separately, using a single concrete compiler run. -/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap ProofSource ProofJobs
open HostFile (Directory Request)
open TermQuote (Snapshot)

/-- The two projections of the stopped guest are not supplied by a prover. -/
def view (p : Plan) (m : Nat → Nat) : Snapshot :=
  ⟨isaSnapshot m,p.source.program,(NativePublication.words m).drop 5120⟩

variable {large : Bool} {p : Plan} {m : Nat → Nat} {n : Nat} {file : Artifact.Bytes}
  {t : Transcript} {files : Files} {s : Snapshot}

private theorem slice (w : Cells) (k : Nat) (len : k ≤ w.length) :
    (words32 w).drop (k*4) = words32 (w.drop k) := by
  have atStart : (words32 (w.take k)).length = k*4 := by
    simp [words32,List.length_flatMap,Backend.Rv64.le,List.map_const',Nat.min_eq_left len]
  conv => lhs; arg 2; arg 1; rw [← List.take_append_drop k w]
  rw [words32,List.flatMap_append]
  exact List.drop_left' atStart

/-- Recover the actual guest payload cells independently of a proof plan,
including on the reservation image sent to the SIMD stage. -/
theorem candidate_payload (candidate : HostFile.candidate m n = some file) :
    words32 ((NativePublication.words m).drop 5120) = file.drop 0x5000 ∧
    read32 (file.drop 0x5000) = some ((NativePublication.words m).drop 5120) := by
  obtain ⟨_,elf,narrow,rfl⟩ := HostFile.candidate_exact.mp candidate
  have start : 5248000 < m 5242879 := elf.1
  have enough : 5120 ≤ (NativePublication.words m).length := by
    rw [NativePublication.words,List.length_map,List.length_range,NativePublication.count]
    change 5120 ≤ m 5242879 - 5242880
    omega
  have eq : (output m).drop 0x5000 = words32 ((NativePublication.words m).drop 5120) := by
    simp only [show output m = words32 (NativePublication.words m) from rfl]
    exact slice (NativePublication.words m) 5120 enough
  rw [eq]
  refine ⟨rfl,read_words ?_⟩
  exact fun w hw => narrow w (List.drop_subset 5120 _ hw)

theorem payload (candidate : HostFile.candidate m n = some file) :
    words32 (view p m).payload = file.drop 0x5000 ∧
    TermQuote.fields (view p m) 2 = Artifact.codes (file.drop 0x5000) ∧
    read32 (file.drop 0x5000) = some (view p m).payload := by
  obtain ⟨packed,read⟩ := candidate_payload candidate
  have fields (s : Snapshot) : TermQuote.fields s 2 = Artifact.codes (words32 s.payload) := rfl
  rw [fields]
  simp only [view]
  exact ⟨packed,congrArg Artifact.codes packed,read⟩

theorem emitted_payload {code xs} (commit : Commit m n (compilerImage xs).data.toList)
    (lower : lowerA code = .ok xs) (fits : xs.length * 4 ≤ 0xec000) :
    (NativePublication.words m).drop 5120 = xs.map RInstr.encode := by
  have exactWords := (candidate_payload (HostFile.candidate_exact.mpr commit.valid)).2
  rw [payload_slice fits,read_words (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact NativeWordBounds.lowerA_bound lower i hi)] at exactWords
  exact (Option.some.inj exactWords).symm

theorem emitted {code xs} (recorded : Recorded code m)
    (commit : Commit m n (compilerImage xs).data.toList)
    (lower : lowerA code = .ok xs) (fits : xs.length * 4 ≤ 0xec000) :
    view p m = ⟨assemble code,p.source.program,xs.map RInstr.encode⟩ := by
  rw [view,recorded.snapshot,emitted_payload commit lower fits]

def publish (large : Bool) (files : Files) (t : Transcript) (dir : Directory) (req : Request)
    (m : Nat → Nat) (n : Nat) : Bool × Directory :=
  match plan large files with
  | none => (false,dir)
  | some p =>
    if check large p (view p m) t then HostFile.install dir req m n else (false,dir)

variable {dir : Directory} {req : Request}

/-- No successful prefix is enough. Every failed parse, dropped or
substituted frame that fails verification, or failed kernel check returns
before staging, irrespective of any previous cursor, reference or verdict. -/
theorem before_stage (bad : ∀ p, From large files p → ¬ Passed large p (view p m) t) :
    publish large files t dir req m n = (false, dir) := by
  unfold publish
  split
  · rfl
  · rename_i q ok
    exact ite_eq_right (fun pass => bad q (plan_iff.mp ok) (check_iff.mp pass))

theorem success : (publish large files t dir req m n).1 = true ↔
    (∃ p, From large files p ∧ Passed large p (view p m) t) ∧
    HostFile.candidate m n = some (output m) ∧ HostFile.Accepted dir req (output m) := by
  have install := (HostFile.install_exact dir req m n).1
  simp only [publish,HostFile.candidate_exact,←plan_iff,←check_iff]
  cases plan large files with
  | none => simp
  | some q =>
    by_cases h : check large q (view q m) t = true <;> simp [h,install,and_assoc]

theorem published :
    let result := publish large files t dir req m n
    result.2 req.name = if result.1 then some (output m) else dir req.name := by
  unfold publish
  split
  · rfl
  · split
    · exact (HostFile.install_exact dir req m n).2
    · rfl

theorem installed (yes : (publish large files t dir req m n).1 = true) :
    ∃ p file, From large files p ∧ Passed large p (view p m) t ∧
      (publish large files t dir req m n).2 req.name = some file ∧
      HostFile.Accepted dir req file ∧ TermQuote.fields (view p m) 2 = Artifact.codes (file.drop 0x5000) ∧
      read32 (file.drop 0x5000) = some (view p m).payload := by
  obtain ⟨⟨p,h,pass⟩,cand,service⟩ := success.mp yes
  exact ⟨p,_,h,pass,published.trans (ite_eq_left yes),service,(payload cand).2⟩

/-- Program, ISA and the *complete* RV64 payload used to elaborate a
certified term. In particular the high bytes of the last ECALL are not
stripped. Each use of a definition is indexed into the preceding table. -/
theorem Passed.elaborated (pass : Passed large p s t) (root : From large files p)
    {d} (mem : d ∈ p.source.decls) (rule : d.rule = .term) :
    ∃ i : Nat, ∃ f table, (ProofTerms.lines p)[i]? = some d ∧
      ProofTerms.Run large s (ProofTerms.lines p) t.terms f table ∧
      ∃ a entry, f.rows[i]? = some a ∧ table[i]? = some entry ∧
        TermSource.Line d.line a ∧ a.name = d.name ∧
        TermSource.Elaborated (TermQuote.quoted s) (f.names.take i) (table.take i) a entry ∧
        ¬ TermKernel.Conv entry.target (.pi (.sort 0) (.var 1)) := by
  obtain ⟨i,f,table,pos,run,a,entry,ha,hd,syntaxRow,name,_,_,safe,_⟩ := pass.term root mem rule
  obtain ⟨q,hq,exactTerms⟩ := run.source.snapshot run.verified ha
  cases Option.some.inj (hd.symm.trans hq)
  exact ⟨i,f,table,pos,run,a,entry,ha,hd,syntaxRow,name,exactTerms,safe⟩

end FormLang.Stage2.ProofGate
