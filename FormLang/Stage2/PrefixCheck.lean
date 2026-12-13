import FormLang.Stage2.Bootstrap
import FormLang.Stage2.Canonical

/-! Stackless text admission before the production streaming compiler erases
token boundaries. The check stops at the first complete statement. Trailing
tokens are rejected by the fetched compiler, not by this preflight. -/
namespace FormLang.Stage2.PrefixCheck
open Front Isa SelfHost

/-- Number of unfilled statement slots. Unlike parseN no AST is retained. -/
def scan : Nat → List Tok → Option (List Tok)
  | 0, ts => some ts
  | n+1, .kw .S :: ts => scan (n+2) ts
  | n+1, .kw .I :: .num _ :: ts => scan (n+2) ts
  | n+1, .kw .W :: .num _ :: ts => scan (n+1) ts
  | n+1, .kw .A :: .num k :: ts =>
    match h : nums (4*k) ts with
    | some (ws,rest) =>
      have short : rest.length ≤ ts.length := by
        obtain ⟨eq,_⟩ := nums_spec _ _ _ _ h
        rw [eq]; simp
      if records ws then scan n rest else none
    | none => none
  | n+1, .kw .L :: .num _ :: .num _ :: ts
  | n+1, .kw .R :: .num _ :: .num _ :: ts
  | n+1, .kw .T :: .num _ :: .num _ :: ts => scan n ts
  | n+1, .kw .P :: .num _ :: .num _ :: .num _ :: ts
  | n+1, .kw .M :: .num _ :: .num _ :: .num _ :: ts => scan n ts
  | n+1, .kw .F :: ts => scan n ts
  | _+1, _ => none
termination_by _ ts => ts.length
decreasing_by all_goals simp only [List.length_cons]; all_goals omega

private def Correct (ts : List Tok) (res : Option (Stmt × List Tok)) : Prop :=
  (∀ s rest, res = some (s,rest) → rest.length < ts.length) ∧
  ∀ k, scan (k+1) ts = res.bind fun v => scan k v.2

private theorem binary {ts : List Tok} {n : Nat} (len : ts.length ≤ n)
    (ih : ∀ xs : List Tok, xs.length ≤ n → Correct xs (parseN n xs))
    (f : Stmt → Stmt → Stmt) (full : List Tok) (lt : ts.length < full.length)
    (eq : ∀ k, scan (k+1) full = scan (k+2) ts) :
    Correct full (match parseN n ts with
      | some (a,r) => (parseN n r).map fun (b,t) => (f a b,t)
      | none => none) := by
  have first := ih ts len
  cases hp : parseN n ts with
  | none =>
    constructor
    · intro _ _ h; contradiction
    · intro k; rw [eq,first.2 (k+1),hp]; rfl
  | some v =>
    obtain ⟨a,r⟩ := v
    have short := first.1 a r hp
    have second := ih r (by omega)
    constructor
    · intro s rest h
      obtain ⟨⟨b,t⟩,p,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact Nat.lt_trans (second.1 b rest p) (Nat.lt_trans short lt)
    · intro k
      rw [eq,first.2 (k+1),hp]
      simp only [Option.bind_some,second.2]
      cases parseN n r <;> rfl

private theorem leaf {ts rest : List Tok} (s : Stmt) (lt : rest.length < ts.length)
    (eq : ∀ k, scan (k+1) ts = scan k rest) : Correct ts (some (s,rest)) := by
  refine ⟨?_,eq⟩
  intro _ _ h; cases h; exact lt

private theorem asm_case (n k : Nat) (ts : List Tok) :
    let xs := Tok.kw .A :: Tok.num k :: ts
    Correct xs (parseN (n+1) xs) := by
  dsimp only
  rw [parseN]
  cases hn : nums (4*k) ts with
  | none => simp [Correct,scan]; intro j; split <;> simp_all
  | some v =>
    obtain ⟨ws,rest⟩ := v
    obtain ⟨eq,_⟩ := nums_spec _ _ _ _ hn
    have reduce (j : Nat) : scan (j+1) (.kw .A :: .num k :: ts) =
        if records ws then scan j rest else none := by
      clear eq
      rw [scan]; split <;> simp_all
    dsimp only
    cases hd : decodeAll ws with
    | none => simp [Correct,reduce,records_iff,hd]
    | some code =>
      by_cases h : assemble code = ws
      · simp only [h,ite_true]
        apply leaf
        · rw [eq]; simp; omega
        · intro j; rw [reduce,ite_eq_left (records_iff ws |>.mpr ⟨code,hd,h⟩)]
      · simp [Correct,reduce,records_iff,hd,h]

private theorem correct (n : Nat) : ∀ ts : List Tok, ts.length ≤ n → Correct ts (parseN n ts) := by
  induction n with
  | zero => intro ts h; have : ts = [] := by simpa using h
            subst ts; simp [Correct,parseN,scan]
  | succ n ih =>
    intro ts bound
    match ts with
    | .kw .S :: ts =>
      rw [parseN]
      exact binary (ts := ts) (by simpa using bound) ih .seq _ (by simp) (by intro k; rw [scan])
    | .kw .I :: .num r :: ts =>
      rw [parseN]
      exact binary (ts := ts) (by simp at bound; omega) ih (.ifz r) _ (by simp; omega) (by intro k; rw [scan])
    | .kw .W :: .num r :: ts =>
      have recOK := ih ts (by simp at bound; omega)
      rw [parseN]
      constructor
      · intro s rest h
        obtain ⟨⟨x,t⟩,hp,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        have := recOK.1 _ _ hp
        simp; omega
      · intro k
        rw [scan,recOK.2]
        cases parseN n ts <;> rfl
    | .kw .A :: .num k :: ts => exact asm_case n k ts
    | .kw .L :: .num _ :: .num _ :: _
    | .kw .R :: .num _ :: .num _ :: _
    | .kw .T :: .num _ :: .num _ :: _
    | .kw .P :: .num _ :: .num _ :: .num _ :: _
    | .kw .M :: .num _ :: .num _ :: .num _ :: _
    | .kw .F :: _ => rw [parseN]; apply leaf _ (by simp <;> omega); intro k; rw [scan]
    | [] => simp [Correct,parseN,scan]
    | .num _ :: _ => simp [Correct,parseN,scan]
    | .kw .I :: [] | .kw .I :: .kw _ :: _ | .kw .W :: [] | .kw .W :: .kw _ :: _
    | .kw .A :: [] | .kw .A :: .kw _ :: _ => simp [Correct,parseN,scan]
    | .kw .L :: [] | .kw .L :: .kw _ :: _ | .kw .L :: .num _ :: [] | .kw .L :: .num _ :: .kw _ :: _
    | .kw .R :: [] | .kw .R :: .kw _ :: _ | .kw .R :: .num _ :: [] | .kw .R :: .num _ :: .kw _ :: _
    | .kw .T :: [] | .kw .T :: .kw _ :: _ | .kw .T :: .num _ :: [] | .kw .T :: .num _ :: .kw _ :: _
      => simp [Correct,parseN,scan]
    | .kw .P :: [] | .kw .P :: .kw _ :: _ | .kw .P :: .num _ :: [] | .kw .P :: .num _ :: .kw _ :: _
    | .kw .P :: .num _ :: .num _ :: [] | .kw .P :: .num _ :: .num _ :: .kw _ :: _
    | .kw .M :: [] | .kw .M :: .kw _ :: _ | .kw .M :: .num _ :: [] | .kw .M :: .num _ :: .kw _ :: _
    | .kw .M :: .num _ :: .num _ :: [] | .kw .M :: .num _ :: .num _ :: .kw _ :: _
      => simp [Correct,parseN,scan]

/-- The preflight finds exactly the suffix the tree parser leaves behind,
including `none` on every malformed prefix. -/
theorem scan_eq (ts : List Tok) : scan 1 ts = (parseN ts.length ts).map Prod.snd := by
  have eq := (correct ts.length ts (Nat.le_refl _)).2 0
  rw [eq]
  cases parseN ts.length ts <;> simp [scan]

/-- For every bounded, NUL-free input, either admission rejects an invalid
prefix or the fetched compiler itself rejects a suffix or emits the exact
reference output. This does not identify the host implementation with Lean. -/
theorem checked (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt)
    (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    match scan 1 (lex cs) with
    | none => parse cs = none
    | some _ => ∃ out cost,
      StepsF (fetchW (loadImg st.mem OUT (assemble (compile pipeline))) OUT (compile pipeline).length)
        0 st (compile pipeline).length out cost ∧
      match parse cs with
      | none => out.mem LENW = 0
      | some p => At out.mem OUT (assemble (compile p)) ∧
          out.mem LENW = OUT + (assemble (compile p)).length := by
  rw [scan_eq]
  cases hp : parseN (lex cs).length (lex cs) with
  | none => simp [parse,hp]
  | some v =>
    obtain ⟨s,rest⟩ := v
    exact pipeline_prefix_agreement hp hz st hin hlen

/-- The numeric stream `0 5 0 0 0` forges the serialized fence. An end
comparison on serialized words alone cannot distinguish these inputs. -/
theorem collision :
    let bad := [48,32,53,32,48,32,48,32,48]
    scan 1 (lex bad) = none ∧ parse bad = none ∧
      (fin bad (none,⟨0,0,[]⟩)).out = (fin [70] (none,⟨0,0,[]⟩)).out ∧
      scan 1 (lex [70]) = some [] := by
  dsimp only
  rw [scan_eq,scan_eq]
  decide +kernel

end FormLang.Stage2.PrefixCheck
