import FormLang.Stage2.ProofExecution
import FormLang.Stage2.NamedControl

/-! Independent executable admission of a scalar ELF transcript. Neither
an AST, Sys buffer, code image nor a success bit is an input. The verifier
compares *all* bytes including the monitor, page tables and terminal ECALL.
This covers the scalar language, not patched vector programs. -/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap ProofSource NativePhysical NativeTrapRun

/-- Language is read from the normalized first root row. -/
def select (p : Plan) : Option (List Nat) :=
  if p.source.language = 1 then
    if p.source.program.isEmpty then none else some p.source.program
  else if p.source.language = 2 then NamedControl.translate p.source.program else none

private def fitsToken : Front.Tok → Bool
  | .kw _ => true
  | .num n => decide (n < 2^64)

private theorem fits_iff (cs : List Nat) :
    (Front.lex cs).all fitsToken = true ↔ Validated.WordsFit cs := by
  rw [List.all_eq_true]
  constructor
  · intro ok n h; exact of_decide_eq_true (ok (.num n) h)
  · intro ok token mem
    cases token with
    | kw => rfl
    | num n => exact decide_eq_true (ok n mem)

variable {p : Plan} {cs : List Nat} {files : Files} {t : Transcript} {bytes : Artifact.Bytes}

theorem select_iff : select p = some cs ↔ Selected p cs := by
  constructor
  · unfold select
    split
    · rename_i sys
      split <;> intro h <;> try contradiction
      rename_i hne
      cases h
      exact .sys sys (by simpa using hne)
    · split <;> intro h <;> try contradiction
      rename_i lang
      obtain ⟨q,admit,rfl⟩ := NamedControl.translate_iff.mp h
      exact .named lang admit.1 admit.lowered admit.2.output
  · intro h
    cases h with
    | sys lang nonempty => simp [select,lang,nonempty]
    | @named q code lang parsed lowered bound =>
      simp only [select,lang,↓reduceIte,show (2:Nat) ≠ 1 by decide,NamedControl.translate,
        NamedControl.compile, NamedControl.parse_iff.mpr parsed]
      change ((NamedControl.lower q.body).filter _).map _ = _
      rw [lowered]
      simp
      exact ⟨code,⟨rfl,bound⟩,rfl⟩

theorem Selected.unique {other} (a : Selected p cs) (b : Selected p other) : cs = other :=
  Option.some.inj ((select_iff.mpr a).symm.trans (select_iff.mpr b))

/-- Replay an observed regular hosted .form build. Proof-only library
checking has no ELF and uses the separate replay predicate. -/
def verify (files : Files) (t : Transcript) (bytes : Artifact.Bytes) : Bool :=
  (plan true files).any fun p =>
  (select p).any fun src =>
    (Front.lex src).all fitsToken &&
    (Front.parse src).any fun ast =>
    (lowerA (compile ast)).toOption.any fun xs =>
      decide (xs.length * 4 ≤ 0xec000) && check true p (expected p ast xs) t &&
        (compilerImage xs).data.toList == bytes

/-- A semantic record of what the scalar verifier recovered, including a
source derivation, not just existence of an accepted byte stream. -/
structure Verified (files : Files) (t : Transcript) (bytes : Artifact.Bytes)
    (p : Plan) (cs : List Nat) (ast : Stmt) (xs : List RInstr) : Prop where
  source : From true files p
  input : Selected p cs
  fit : Validated.WordsFit cs
  parsed : Front.parse cs = some ast
  lower : lowerA (compile ast) = .ok xs
  size : xs.length * 4 ≤ 0xec000
  passed : Passed true p (expected p ast xs) t
  exact : (compilerImage xs).data.toList = bytes

private theorem any {α : Type} (x : Option α) (f : α → Bool) :
    x.any f = true ↔ ∃ a, x = some a ∧ f a = true := by cases x <;> simp

private theorem toOption {α : Type} (x : Except String α) (v : α) :
    x.toOption = some v ↔ x = .ok v := by cases x <;> simp [Except.toOption]

theorem verify_iff : verify files t bytes = true ↔
    ∃ p cs ast xs, Verified files t bytes p cs ast xs := by
  simp only [verify,any,plan_iff,select_iff,Bool.and_eq_true,fits_iff,toOption,
    decide_eq_true_eq,check_iff,beq_iff_eq]
  constructor
  · rintro ⟨p,src,cs,input,fit,ast,parsed,xs,lower,⟨size,pass⟩,same⟩
    exact ⟨p,cs,ast,xs,src,input,fit,parsed,lower,size,pass,same⟩
  · rintro ⟨p,cs,ast,xs,h⟩
    exact ⟨p,h.source,cs,h.input,h.fit,ast,h.parsed,xs,h.lower,⟨h.size,h.passed⟩,h.exact⟩

/-- The closure supplies all compiler inputs. The chosen hardware world,
counter and file-service results need not be known to the verifier. -/
theorem verify_live {world} (ok : verify files t bytes = true) (counter : Nat) (hw : Reliable world) :
    ∃ p cs ast xs data img v n b final, Verified files t bytes p cs ast xs ∧
      Artifact.codes data = cs ∧ CompilerRun img data v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed data)) counter 5554 n v b final ∧
      Corresponds final v ∧ NativeFileProtocol.extract (ramCells final) cs.length = some bytes ∧
      Application ast bytes ∧ Runnable ast bytes ∧
      ∀ dir req, Outcome true files p ast xs (ramCells final) cs.length t dir req ∧
        let result := publish true files t dir req (ramCells final) cs.length
        (result.1 = true ↔ HostFile.Accepted dir req bytes) ∧
          result.2 req.name = if result.1 then some bytes else dir req.name := by
  obtain ⟨p,cs,ast,xs,h⟩ := verify_iff.mp ok
  obtain ⟨data,img,v,n,b,final,codes,run,live,related,extracted,post⟩ :=
    execute h.source h.input h.parsed h.fit h.lower h.size counter hw
  have app := application_correct h.lower h.size
  have consume : Runnable ast (compilerImage xs).data.toList := app.live (image_fits h.size)
  rw [h.exact] at app consume extracted
  refine ⟨p,cs,ast,xs,data,img,v,n,b,final,h,codes,run,live,related,extracted,app,consume,?_⟩
  intro dir req
  have delivered := post t dir req
  refine ⟨delivered,?_⟩
  dsimp only
  constructor
  · rw [delivered.success,and_iff_right h.passed,h.exact]
  · rw [delivered.entry,h.exact]

end FormLang.Stage2.ProofGate
