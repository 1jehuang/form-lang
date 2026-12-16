import FormLang.Stage2.TermQuoteCode
import FormLang.Stage2.TermQuoteData

/-!
# The ordinary terms denoted by reflection

The seven binders are `W I even odd z row nil`, in that order. The
universe indices are one above the numeral in `Type2` and `Type3`.
This description does not use the output tables or any checker verdict.
It works for every fixed row width, not just four and one.
-/
namespace FormLang.Stage2.TermQuote
open TermKernel

/-- In the domain of `row`, `slot` counts preceding anonymous binders. -/
def rowDomain : Nat → Nat → Term
  | 0, slot => .pi (.var (slot + 4)) (.var (slot + 5))
  | n+1, slot => .pi (.var (slot + 5)) (rowDomain n (slot + 1))

/-- `even` and `odd` denote doubling and doubling plus one, respectively.
Thus it is the *outermost* application that supplies the low bit. -/
def digitTerm : List Bool → Term
  | [] => .var 3
  | b :: bs => .app (.var (if b then 4 else 5)) (digitTerm bs)

def fieldsTerm (f : Term) (ws : List Nat) : Term :=
  ws.foldl (fun t w => .app t (digitTerm (bits w))) f

def bodyTerm (rs : List (List Nat)) : Term :=
  rs.foldr (fun ws tail => .app (fieldsTerm (.var 2) ws) tail) (.var 1)

def foldTerm (width : Nat) (rs : List (List Nat)) : Term :=
  .lam (.sort 3) (.lam (.sort 4) (.lam (.pi (.var 2) (.var 3))
    (.lam (.pi (.var 3) (.var 4)) (.lam (.var 4) (.lam (rowDomain width 0)
      (.lam (.var 5) (bodyTerm rs)))))))

def foldType (width : Nat) : Term :=
  .pi (.sort 3) (.pi (.sort 4) (.pi (.pi (.var 2) (.var 3))
    (.pi (.pi (.var 3) (.var 4)) (.pi (.var 4) (.pi (rowDomain width 0)
      (.pi (.var 5) (.var 6)))))))

private theorem domain_normal (n slot : Nat) : (rowDomain n slot).Normal := by
  induction n generalizing slot with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih => exact ⟨trivial, ih _⟩

private theorem digit_normal (bs : List Bool) : (digitTerm bs).Normal := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact ⟨trivial,ih,trivial⟩

private theorem fields_normal (ws : List Nat) {f : Term} (h : f.Normal) (head : f.NotLam) :
    (fieldsTerm f ws).Normal ∧ (fieldsTerm f ws).NotLam := by
  induction ws generalizing f with
  | nil => exact ⟨h, head⟩
  | cons w ws ih =>
    exact ih (f := .app f (digitTerm (bits w))) ⟨h, digit_normal _, head⟩ trivial

private theorem body_normal (rs : List (List Nat)) : (bodyTerm rs).Normal := by
  induction rs with
  | nil => trivial
  | cons ws rs ih =>
    have h := fields_normal ws (f := .var 2) trivial trivial
    exact ⟨h.1, ih, h.2⟩

theorem foldTerm_normal (width : Nat) (rs : List (List Nat)) : (foldTerm width rs).Normal :=
  ⟨trivial, trivial, ⟨trivial,trivial⟩, ⟨trivial,trivial⟩, trivial, domain_normal _ _,
    trivial, body_normal rs⟩

theorem foldType_normal (width : Nat) : (foldType width).Normal :=
  ⟨trivial, trivial, ⟨trivial,trivial⟩, ⟨trivial,trivial⟩, trivial, domain_normal _ _,
    trivial, trivial⟩

/-! ## Direct derivations, independent of stack, fuel or heap capacity -/

private theorem domain_shift (n slot cut d : Nat) (le : cut ≤ slot) :
    (rowDomain n slot).shift d cut = rowDomain n (slot+d) := by
  induction n generalizing slot cut with
  | zero => simp [rowDomain, Term.shift, show ¬slot + 4 ≤ cut by omega,
      show ¬slot + 5 ≤ cut + 1 by omega, Nat.add_right_comm slot _ d]
  | succ n ih =>
    simp only [rowDomain, Term.shift, ite_eq_right (show ¬slot + 5 ≤ cut by omega),
      ih (slot + 1) (cut + 1) (by omega), Nat.add_right_comm slot _ d]

private theorem domain_subst (x : Term) (n slot cut : Nat) (le : cut ≤ slot) :
    (rowDomain n (slot+1)).subst x cut = rowDomain n slot := by
  induction n generalizing slot cut with
  | zero =>
    simp only [rowDomain, Term.subst]
    repeat' first | rfl | (exfalso; omega) | split
  | succ n ih =>
    simp only [rowDomain, Term.subst, ih (slot + 1) (cut + 1) (by omega)]
    repeat' first | rfl | (exfalso; omega) | split

private theorem wordArrow {Γ : List Term} {i : Nat} (w : Γ[i]? = some (.sort 3)) :
    Typing Γ (.pi (.var (i+1)) (.var (i+2))) (.sort 3) :=
  .pi (u := 3) (v := 3) (.var w) (.var (i := i+1) (a := .sort 3) w)

private theorem domain_typing {Γ : List Term} {slot : Nat}
    (w : Γ[slot+4]? = some (.sort 3)) (i : Γ[slot+3]? = some (.sort 4)) (n : Nat) :
    Typing Γ (rowDomain n slot) (.sort 4) := by
  induction n generalizing Γ slot with
  | zero =>
    exact .pi (u := 4) (v := 4) (.var i) (.var (i := slot+4) (a := .sort 4) i)
  | succ n ih =>
    exact .pi (u := 3) (v := 4) (.var w) (ih (slot := slot+1) w i)

private def context (width : Nat) : List Term :=
  [.var 5, rowDomain width 0, .var 4, .pi (.var 3) (.var 4), .pi (.var 2) (.var 3),
    .sort 4, .sort 3]

private theorem digit_typing (width : Nat) (bs : List Bool) :
    Typing (context width) (digitTerm bs) (.var 7) := by
  induction bs with
  | nil => exact .var (i := 2) (a := .var 4) rfl
  | cons b bs ih =>
    cases b
    · have even : Typing (context width) (.var 5) (.pi (.var 7) (.var 8)) :=
        .var (i := 4) (a := .pi (.var 2) (.var 3)) rfl
      exact .app even ih .refl trivial
    · have odd : Typing (context width) (.var 4) (.pi (.var 7) (.var 8)) :=
        .var (i := 3) (a := .pi (.var 3) (.var 4)) rfl
      exact .app odd ih .refl trivial

private theorem fields_typing (width : Nat) (ws : List Nat) {f : Term}
    (fn : Typing (context width) f (rowDomain ws.length 2)) :
    Typing (context width) (fieldsTerm f ws) (rowDomain 0 2) := by
  induction ws generalizing f with
  | nil => exact fn
  | cons w ws ih =>
    refine ih (f := .app f (digitTerm (bits w)))
      (.app (b := rowDomain ws.length 3) fn (digit_typing width _) ?_ (domain_normal _ _))
    rw [domain_subst _ _ 2 0 (by decide)]
    exact .refl

private theorem body_typing {width : Nat} {rs : List (List Nat)}
    (sizes : ∀ row ∈ rs, row.length = width) :
    Typing (context width) (bodyTerm rs) (.var 6) := by
  induction rs with
  | nil => exact .var (i := 0) (a := .var 5) rfl
  | cons ws rs ih =>
    have row : Typing (context width) (.var 2) (rowDomain ws.length 2) := by
      rw [sizes ws (.head _), ← domain_shift width 0 0 2 (by decide)]
      exact .var (i := 1) (a := rowDomain width 0) rfl
    exact .app (b := .var 7) (fields_typing width ws row)
      (ih fun r h => sizes r (.tail _ h)) .refl trivial

/-- The mathematical type of the expansion, not an assumption about
what the checker inferred. All row lengths must match the header. -/
theorem foldTerm_typing {width : Nat} {rs : List (List Nat)}
    (sizes : ∀ row ∈ rs, row.length = width) :
    Typing [] (foldTerm width rs) (foldType width) := by
  refine .lam .sort (.lam .sort (.lam (wordArrow (i := 1) rfl)
    (.lam (wordArrow (i := 2) rfl) (.lam (u := 3) ?_ (.lam (domain_typing (slot := 0) rfl rfl width)
      (.lam (u := 4) ?_ (body_typing sizes)))))))
  · exact .var (i := 3) (a := .sort 3) rfl
  · exact .var (i := 4) (a := .sort 4) rfl

theorem foldType_typing (width : Nat) : Typing [] (foldType width) (.sort 5) := by
  refine .pi (u := 4) (v := 5) .sort (.pi (u := 5) (v := 4) .sort
    (.pi (u := 3) (v := 4) (wordArrow (i := 1) rfl)
      (.pi (u := 3) (v := 4) (wordArrow (i := 2) rfl)
        (.pi (u := 3) (v := 4) ?_ (.pi (u := 4) (v := 4) (domain_typing (slot := 0) rfl rfl width)
          (.pi (u := 4) (v := 4) ?_ ?_))))))
  · exact .var (i := 3) (a := .sort 3) rfl
  · exact .var (i := 4) (a := .sort 4) rfl
  · exact .var (i := 5) (a := .sort 4) rfl

theorem foldTerm_closed {width : Nat} {rs : List (List Nat)}
    (sizes : ∀ row ∈ rs, row.length = width) : (foldTerm width rs).Scoped 0 :=
  ((foldTerm_typing sizes).scoped trivial).1

/-! ## Reading the data back, without consulting the original snapshot -/

private def readWord : Term → Option Nat
  | .var 3 => some 0
  | .app (.var 4) x => (readWord x).map fun n => 2*n + 1
  | .app (.var 5) x => (readWord x).map fun n => 2*n
  | _ => none

private theorem readWord_exact (w : Nat) : readWord (digitTerm (bits w)) = some w := by
  by_cases zero : w = 0
  · subst w; rfl
  rw [bits_cons zero, digitTerm, Nat.testBit_zero]
  have tail := readWord_exact (w / 2)
  split <;> simp only [readWord, tail, Option.map_some, Option.some.injEq, decide_eq_true_eq] at * <;>
    omega
termination_by w
decreasing_by omega

private def readFields : Term → List Nat → Option (List Nat)
  | .var 2, tail => some tail
  | .app f x, tail => do readFields f ((← readWord x) :: tail)
  | _, _ => none

private theorem readFields_exact (ws : List Nat) (f : Term) (tail : List Nat) :
    readFields (fieldsTerm f ws) tail = readFields f (ws ++ tail) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change readFields (fieldsTerm (.app f (digitTerm (bits w))) ws) tail = _
    rw [ih, readFields, readWord_exact]
    rfl

private def readBody (row : List Nat → α → α) (nil : α) : Term → Option α
  | .var 1 => some nil
  | .app f t => do return row (← readFields f []) (← readBody row nil t)
  | _ => none

/-- Interpret the body under the seven binders, using natural-number
digits and any given row algebra. This is a projection, not a validator
of arbitrary lambda domains or a replacement for the kernel. -/
def interpret (row : List Nat → α → α) (nil : α) : Term → Option α
  | .lam _ (.lam _ (.lam _ (.lam _ (.lam _ (.lam _ (.lam _ body)))))) => readBody row nil body
  | _ => none

theorem interpret_foldTerm (width : Nat) (rs : List (List Nat)) (row : List Nat → α → α) (nil : α) :
    interpret row nil (foldTerm width rs) = some (rs.foldr row nil) := by
  change readBody row nil (bodyTerm rs) = _
  induction rs with
  | nil => rfl
  | cons ws rs ih =>
    change readBody row nil (.app (fieldsTerm (.var 2) ws) (bodyTerm rs)) = _
    rw [readBody, readFields_exact, List.append_nil, ih]
    rfl

theorem recover_foldTerm (width : Nat) (rs : List (List Nat)) :
    interpret List.cons [] (foldTerm width rs) = some rs := by
  rw [interpret_foldTerm]
  simp

end FormLang.Stage2.TermQuote
