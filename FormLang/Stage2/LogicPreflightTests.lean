import FormLang.Stage2.ProofLogicGuestGuard

/-! Controls for reversing the prefix expansion in `ProofSource`. -/
namespace FormLang.Stage2.ProofLogic.PreflightTests
open ProofSource (Logic ascii)
open LogicSource (parse pack ident)

-- A syntactically valid expanded packet alone is insufficient. The first
-- injected right parenthesis need not close the injected left one unless
-- this premise itself came from a successful earlier source parse.
private theorem broken_premise :
    let g := ascii "A) -> (B"
    let p : Logic := ⟨ascii "C",[ascii "u"],ascii "exact 1"⟩
    parse g (ascii "intro") = none ∧
      parse (p.statement [g]) (p.script [g]) = some
        (.imp (.name (ident (ascii "A"))) (.imp (.name (ident (ascii "B")))
          (.name (ident (ascii "C")))),none,pack [.intro,.exact 1]) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  decide +kernel

-- A generated `intro;` never lets induction sneak into a used proof, and
-- cannot turn empty or semicolon-terminated tactics into a valid script.
private theorem malformed_scripts :
    ["induction X; split", "", "intro;", "at 1 x"].all (fun t =>
      let p : Logic := ⟨ascii "Holds[X]",[ascii "a"],ascii t⟩
      let gs := [ascii "A"]
      (parse (p.statement gs) (p.script gs)).isNone) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ascii]
  repeat rw [String.toList_ofList]
  decide +kernel

-- Two uses of the same quantified statement still contribute two premises.
-- No imported generalization enters the current eigenvariable environment.
private theorem repeated_binder :
    let g := ascii "forall i. P[i] -> P[i]"
    let gs := [g,g]
    let p : Logic := ⟨g,[ascii "id",ascii "id"],ascii "generalize x; at 1 x"⟩
    let x := LogicLedger.Expr.extra (α := Nat) (ident (ascii "P"))
    let f : LogicLedger.Statement := .extra (.imp x x)
    parse (p.statement gs) (p.script gs) = some
      (.imp f (.imp f f),none,pack [.intro,.intro,.generalize 1,.atIndex 1 1]) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  decide +kernel

end FormLang.Stage2.ProofLogic.PreflightTests
