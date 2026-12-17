import FormLang.Stage2.LogicPreflightBinding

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

-- An atom with an `intro` is correctly represented but not provable by
-- that tactic. Exercise the publication theorem on a real eight-word frame
-- with no assumption of a successful checker or a supplied certificate.
private def atom : ProofSource.Decl :=
  ⟨ascii "fact",[],.logic ⟨ascii "A",[],ascii "intro"⟩⟩
private def frame : LogicCheck.Frame := [1,524293,0,0,0,0,0,0]

private theorem atom_publication :
    LogicParserGuest.Published frame (.name (ident (ascii "A"))) none [.intro] := by
  let f := goalOf (.name (ident (ascii "A"))) none
  let lab : LogicCheck.Labels := fun p => if p = 524293 then some f else none
  have eq : ∀ {p x}, lab p = some x → p = 524293 ∧ f = x := by
    intro p x h
    simp [lab] at h
    exact h
  refine ⟨by decide +kernel,lab,524293,524296,0,?_,rfl,by decide,by decide,?_,?_,?_⟩
  · intro p x h
    obtain ⟨rfl,rfl⟩ := eq h
    rfl
  · intro p x h
    obtain ⟨rfl,_⟩ := eq h
    decide
  · intro p x t k h addr
    obtain ⟨rfl,_⟩ := eq h
    change some (0,0,0) = some (3,t,k) at addr
    cases addr
  · intro p q x y t u k h h' _ _ lt
    obtain ⟨rfl,_⟩ := eq h
    obtain ⟨rfl,_⟩ := eq h'
    exact absurd lt (Nat.lt_irrefl _)

private theorem no_checker_guard :
    preflight [⟨atom,[]⟩] [frame] = true ∧ LogicCheck.check frame = false := by
  refine ⟨?_,by decide +kernel⟩
  apply preflight_of_publications (ds := [atom]) (publish := fun _ => frame)
  · exact .cons ⟨.nil,by decide +kernel⟩ (.nil _)
  · exact .cons (by simp) .nil
  · intro a hit
    cases List.mem_singleton.mp hit
    exact ⟨_,_,_,by rfl,atom_publication⟩

-- Changing only a `use` name leaves the payload and checker verdict alone
-- but must not bind that claim to an absent declaration.
private def useFact (n : ProofJobs.Cells) : Logic := ⟨ascii "A",[n],ascii "exact 1"⟩
private def imported (n : ProofJobs.Cells) : ProofSource.Bound :=
  ⟨⟨ascii "again",[],.logic (useFact n)⟩,[ascii "A"]⟩
private def reuse : LogicCheck.Frame := [2,524299,0,0,0,2,1,0,0,0,0,1,524296,524296]

private theorem scope_matters :
    (useFact atom.name).payload [ascii "A"] = (useFact (ascii "absent")).payload [ascii "A"] ∧
    LogicCheck.check reuse = true ∧
    preflight [⟨atom,[]⟩,imported atom.name] [frame,reuse] = true ∧
    preflight [⟨atom,[]⟩,imported (ascii "absent")] [frame,reuse] = false := by
  decide +kernel

end FormLang.Stage2.ProofLogic.PreflightTests
