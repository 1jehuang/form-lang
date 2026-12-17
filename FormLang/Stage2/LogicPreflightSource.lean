import FormLang.Stage2.LogicPreflightFormula

/-!
# Source and ledger consequences of parsing a generated payload

An `intro;` is a whole command plus a separator. Removing it leaves a
nonempty direct script, with precisely the same generalization numbers.
Combine this with implication cancellation for each `use` in source order.
-/
namespace FormLang.Stage2.LogicSource
open LogicLedger

variable {ind : Option Nat} {steps : List LogicCheck.Tactic}

private theorem Command.intro_head {cmd t next tail rest} (h : Command [] cmd t next)
    (eq : Token.name (ascii "intro") :: tail = cmd ++ rest) :
    cmd = [.name (ascii "intro")] ∧ t = .intro ∧ next = [] := by
  have key := congrArg List.head? eq
  cases h with
  | intro => exact ⟨rfl,rfl,rfl⟩
  | _ => exact absurd key (by simp only [List.cons_append,List.head?_cons]; decide)

private theorem Proof.unintro {ts} (proof : Proof (.name (ascii "intro") :: .semi :: ts) ind steps) :
    ∃ tail, steps = .intro :: tail ∧ ind = none ∧ Proof ts none tail := by
  generalize eq : Token.name (ascii "intro") :: .semi :: ts = stream at proof
  cases proof with
  | induction => exact absurd (congrArg List.head? eq) (by simp only [List.head?_cons]; decide)
  | direct parsed =>
    cases parsed with
    | last cmd =>
      obtain ⟨rfl,_,_⟩ := cmd.intro_head (eq.trans (List.append_nil _).symm)
      cases (List.cons.inj eq).2
    | more cmd rest =>
      obtain ⟨rfl,rfl,rfl⟩ := cmd.intro_head eq
      simp only [List.singleton_append,List.cons.injEq,true_and] at eq
      subst ts
      exact ⟨_,rfl,rfl,.direct rest⟩

/-- Strip the paired `use` expansion, without an assumption about either
unexpanded slice of the current declaration. -/
theorem Parsed.unprefix {g goal sc : Bytes} {a z : Statement} (earlier : Claim g a)
    (h : Parsed (ProofSource.premise g ++ goal) (ProofSource.ascii "intro;" ++ sc) z ind steps) :
    ∃ b tail, z = .imp a b ∧ ind = none ∧ steps = .intro :: tail ∧ Parsed goal sc b none tail := by
  obtain ⟨size,claim,⟨ts,lexed,proof⟩,count,_⟩ := h
  obtain ⟨b,sub,rfl⟩ := earlier.unprefix claim
  change Lex (105 :: 110 :: 116 :: 114 :: 111 :: 59 :: sc) ts at lexed
  obtain ⟨_,rfl,semi⟩ := lexed.firstToken rfl (t := .name (ascii "intro")) (more := 59 :: sc) rfl
  obtain ⟨_,rfl,rest⟩ := semi.firstToken rfl (t := .semi) rfl
  obtain ⟨tail,rfl,rfl,direct⟩ := proof.unintro
  rw [List.length_append,List.length_append] at size
  rw [List.length_cons] at count
  exact ⟨b,tail,rfl,rfl,rfl,by omega,sub,⟨_,rest,direct⟩,by omega,by simp⟩

end FormLang.Stage2.LogicSource

namespace FormLang.Stage2.ProofSource
open LogicSource (ident pack encode)
open LogicLedger (Statement introPrefix addUses)

/-- Resolve statement spelling and the two script lengths together. A
repeat of a name repeats its very same premise. The saved claim of an
import, rather than any implication added by that import's own uses, is
what `addUses` needs here. -/
theorem Dependencies.unexpand {prior : List Decl} {prev : LogicLedger.Earlier}
    {used gs : List ProofJobs.Cells} {p : Logic} {goal : Statement} {ind steps}
    (deps : Dependencies prior used gs)
    (lookup : ∀ {name g}, Earlier prior name g →
      ∃ s, prev.lookup (ident name) = some s ∧ LogicSource.Claim g s)
    (parsed : LogicSource.Parsed (p.statement gs) (p.script gs) goal ind steps) :
    ∃ claim own, LogicSource.parse p.goal p.tactics = some (claim,ind,own) ∧
      addUses prev claim (used.map ident) = some goal ∧
      pack steps = gs.flatMap (fun _ => encode .intro) ++ own ∧
      introPrefix (used.map ident).length steps = true ∧ (ind = none ∨ used.map ident = []) := by
  induction deps generalizing goal ind steps with
  | nil =>
    obtain ⟨_,_,proof⟩ := parsed.proof
    refine ⟨goal,pack steps,LogicSource.parse_iff.mpr ⟨_,parsed,rfl⟩,rfl,rfl,?_,.inr rfl⟩
    have pos := proof.nonempty
    cases steps with
    | nil => contradiction
    | cons => rfl
  | cons head _ ih =>
    obtain ⟨_,hit,earlier⟩ := lookup head
    simp only [Logic.statement,Logic.script,List.flatMap_cons,List.append_assoc] at parsed
    obtain ⟨_,tail,rfl,rfl,rfl,rest⟩ := LogicSource.Parsed.unprefix earlier parsed
    obtain ⟨claim,own,src,added,packed,intros,_⟩ := ih rest
    refine ⟨claim,own,src,?_,?_,?_,.inl rfl⟩
    · rw [List.map_cons,addUses,hit,added]
    · rw [show pack (.intro :: tail) = encode .intro ++ pack tail by rfl,packed,
        List.flatMap_cons,List.append_assoc]
    · rw [List.map_cons,List.length_cons,introPrefix]; exact intros

end FormLang.Stage2.ProofSource
