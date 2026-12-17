import FormLang.Stage2.RegisterGuestTable

/-! A failed *lexical* scan has a first bad token: either an illegal
control byte or a maximal decimal that fails its size or overflow guard.
The description retains the valid prefix, with the original bytes of
comments and spaces, so the guest can execute up to that failure. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open NamedParse
open NamedControl (Tracks)

inductive Broken : Bytes → Prop where
  | control {c rest} (bad : c < 9 ∨ 13 < c ∧ c < 32) : Broken (c :: rest)
  | overflow {c cs rest} (digits : ∀ x ∈ c :: cs, Digit x) (stop : Stops Digit rest)
      (bad : ¬∃ v, Decimal (c :: cs) v) : Broken (c :: (cs ++ rest))
  | name {c cs rest} (id : Identifier (c :: cs)) (stop : Stops Part rest) (tail : Broken rest) :
      Broken (c :: (cs ++ rest))
  | lit {c cs rest v} (ok : Decimal (c :: cs) v) (stop : Stops Digit rest) (tail : Broken rest) :
      Broken (c :: (cs ++ rest))
  | sym {c rest} (sym : Symbol c) (tail : Broken rest) : Broken (c :: rest)
  | comment {cs rest} (body : ∀ c ∈ cs, Nonbreak c) (stop : Stops Nonbreak rest)
      (tail : Broken rest) : Broken (35 :: (cs ++ rest))
  | line {c rest} (br : c = 10 ∨ c = 13) (tail : Broken rest) : Broken (c :: rest)
  | space {c rest} (sp : Space c) (tail : Broken rest) : Broken (c :: rest)

private theorem cut {P : Nat → Prop} {test : Nat → Bool} (spec : ∀ c, test c = true ↔ P c)
    (xs : Bytes) : ∃ body rest, xs = body ++ rest ∧ (∀ x ∈ body, P x) ∧ Stops P rest := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,trivial⟩
  | cons c xs ih =>
    by_cases yes : test c = true
    · obtain ⟨body,rest,rfl,all,stop⟩ := ih
      exact ⟨c :: body,rest,rfl,List.forall_mem_cons.mpr ⟨(spec c).mp yes,all⟩,stop⟩
    · exact ⟨[],c :: xs,rfl,by simp,mt (spec c).mpr yes⟩

private theorem broken_aux (fuel : Nat) {xs : Bytes} {dirty g : Bool} (room : xs.length ≤ fuel)
    (bad : ¬∃ ts, Tracks dirty g xs ts) : Broken xs := by
  induction fuel generalizing xs dirty g with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; exact (bad ⟨_,.done⟩).elim
  | succ fuel ih =>
    cases xs with
    | nil => exact (bad ⟨_,.done⟩).elim
    | cons c xs =>
      rw [List.length_cons] at room
      by_cases first : initial c = true
      · obtain ⟨cs,rest,rfl,parts,stop⟩ := cut part_iff xs
        rw [List.length_append] at room
        have id : Identifier (c :: cs) := ⟨(initial_iff c).mp first,parts⟩
        refine .name id stop (ih (dirty := true) (g := false) (by omega) ?_)
        rintro ⟨_,tail⟩; exact bad ⟨_,.name id stop tail⟩
      by_cases num : digit c = true
      · obtain ⟨cs,rest,rfl,all,stop⟩ := cut digit_iff xs
        rw [List.length_append] at room
        cases hit : decimal (c :: cs) with
        | none =>
          exact .overflow (List.forall_mem_cons.mpr ⟨(digit_iff c).mp num,all⟩) stop
            ((decimal_reject _).mp hit)
        | some v =>
          have ok := (decimal_iff _ _).mp hit
          refine .lit ok stop (ih (dirty := true) (g := false) (by omega) ?_)
          rintro ⟨_,tail⟩; exact bad ⟨_,.lit ok stop tail⟩
      by_cases hash : c = 35
      · subst c
        obtain ⟨cs,rest,rfl,body,stop⟩ := cut (P := Nonbreak) (test := fun x => x != 10 && x != 13)
          (by simp [Nonbreak]) xs
        rw [List.length_append] at room
        refine .comment body stop (ih (dirty := dirty) (g := g) (by omega) ?_)
        rintro ⟨_,tail⟩; exact bad ⟨_,.comment body stop tail⟩
      by_cases br : c = 10 ∨ c = 13
      · refine .line br (ih (dirty := false) (g := false) (by omega) ?_)
        rintro ⟨_,tail⟩; exact bad ⟨_,.line br tail⟩
      by_cases big : 32 < c
      · have sym : Symbol c := ⟨big,hash,fun h => h.elim (mt (initial_iff _).mpr first)
          (mt (digit_iff _).mpr num)⟩
        refine .sym sym (ih (dirty := true) (g := false) (by omega) ?_)
        rintro ⟨_,tail⟩; exact bad ⟨_,.sym sym tail⟩
      by_cases small : c < 9 ∨ 13 < c ∧ c < 32
      · exact .control small
      have sp : Space c := by unfold Space; omega
      refine .space sp (ih (dirty := dirty) (g := dirty) (by omega) ?_)
      rintro ⟨_,tail⟩; exact bad ⟨_,.space sp tail⟩

theorem broken {xs : Bytes} (span : Span xs) (bad : NamedControl.scan xs = none) : Broken xs := by
  refine broken_aux xs.length (dirty := false) (g := false) (Nat.le_refl _) ?_
  rintro ⟨ts,track⟩
  have hit := NamedControl.scan_iff.mpr ⟨span,track⟩
  rw [bad] at hit; contradiction

end FormLang.Stage2.RegisterGuest.Lexer
