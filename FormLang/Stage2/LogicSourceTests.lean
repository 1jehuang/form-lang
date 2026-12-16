import FormLang.Stage2.LogicSource

/-!
Kernel checks of stripped library source and syntax boundaries. The frames
supply only the expected tactic words, not input to the parser. In particular
this file does not claim that symbol resolution alone checks a deduction.
-/
namespace FormLang.Stage2.LogicSource.Tests

private def x := ident (ascii "X")
private def y := ident (ascii "Y")

-- Ledger.form, `decompose`. Its directive does not contribute a triple.
set_option maxRecDepth 2048 in
private theorem decompose :
    parse (ascii "Holds[X,Y] -> Holds[X] & Holds[Y]")
      (ascii "induction X; split; intro; split; intro; exact 2; exact 1; intro; intro; " ++
        ascii "cases 2; mp 1 4; cases 5; split; split; exact 3; exact 6; exact 7") =
    some (.imp (.ledger [x,y]) (.conj (.ledger [x]) (.ledger [y])), some x,
      (LogicLedger.Regression.decompose.frame.drop 2).take (3 * 16)) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  rfl

-- BoundLedger.form, `close`. The first binder ends at the closing
-- parenthesis. The second extends through the final implication.
set_option maxRecDepth 2048 in
private theorem close :
    let meets := ident (ascii "Meets")
    let floor := ident (ascii "Floor")
    parse (ascii "(forall q. Meets[q] -> Holds[] -> Floor[q]) -> forall q. Meets[q] -> Floor[q]")
      (ascii "intro; generalize p; intro; at 1 p; mp 3 2; apply 4; intro; exact 5") =
    some (.imp (.extra (.imp (.extra meets) (.imp (.ledger []) (.extra floor))))
        (.extra (.imp (.extra meets) (.extra floor))), none,
      [0,0,0, 6,0,1, 0,0,0, 7,1,1, 5,3,2, 3,4,0, 0,0,0, 2,5,0]) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  rfl

private theorem precedence :
    parse (ascii "X & Y & X -> Y -> X") (ascii "intro; exact 00001") =
    some (.imp (.conj (.name x) (.conj (.name y) (.name x))) (.imp (.name y) (.name x)),
      none, [0,0,0, 2,1,0]) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  rfl

-- Long names sharing their first nine letters must remain different. Even
-- an earlier but non-most-recent variable can be named at the source level.
private theorem indices :
    parse (ascii "X")
      (ascii "generalize abcdefghiX;generalize abcdefghiY;at 1 abcdefghiX;at 2 abcdefghiY") =
    some (.name x, none, [6,0,1, 6,0,2, 7,1,1, 7,2,2]) := by
  unfold ascii
  repeat rw [String.toList_ofList]
  rfl

private theorem bad_statements :
    ["A B", "A - > B", "A\n", "A\x00", "(A -> B", "P[i]", "forall i. P[j]",
     "forall i. forall j. P[j]", "Holds[X,]", "Holds[1]"].all
      (fun g => (parse (ascii g) (ascii "intro")).isNone) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ascii]
  repeat rw [String.toList_ofList]
  decide +kernel

private theorem bad_commands :
    ["", "intro;", "use old; intro", "exact 000001", "mp 1", "split 1", "generalizeX i",
     "at 1 k", "generalize k;at 1k", "generalize k;generalize k", "intro; induction X; split"].all
      (fun t => (parse (ascii "Holds[X]") (ascii t)).isNone) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ascii]
  repeat rw [String.toList_ofList]
  decide +kernel

private theorem bad_induction :
    ["X & Holds[Y]", "Holds[Y,X]", "Holds[X] & (forall i. Holds[X,X])"].all
      (fun g => (parse (ascii g) (ascii "induction X; split")).isNone) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ascii]
  repeat rw [String.toList_ofList]
  decide +kernel

end FormLang.Stage2.LogicSource.Tests
