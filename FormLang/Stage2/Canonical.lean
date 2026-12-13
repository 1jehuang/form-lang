import FormLang.Sys.Encode

/-! Exact per-record checks for raw assembly admission. Record tags,
operand padding, negative zero and width errors must all be rejected. -/
namespace FormLang.Stage2.PrefixCheck
open Isa

def canonical (op a b c : Nat) : Bool :=
  match op with
  | 0 | 3 | 4 => c == 0
  | 1 | 2 => true
  | 5 => a == 0 && b == 0 && c == 0
  | 6 => b == 0 || (b == 1 && c != 0)
  | 7 => c == 0 && (a == 0 || (a == 1 && b != 0))
  | 8 | 9 => c ≤ 2
  | _ => false

private theorem sign (s m : Nat) :
    (encInt (decInt s m)).1 = s ∧ (encInt (decInt s m)).2 = m ↔
      s = 0 ∨ (s = 1 ∧ m ≠ 0) := by
  unfold encInt decInt
  split <;> split <;> simp <;> omega

private theorem width (c : Nat) : c ≤ 2 ↔ ∃ k, decSW c = some k ∧ encSW k = c := by
  match c with
  | 0 | 1 | 2 => simp [decSW,encSW]
  | _+3 => simp [decSW]

theorem canonical_iff (op a b c : Nat) :
    canonical op a b c = true ↔ ∃ i, decode1 op a b c = some i ∧ encode i = [op,a,b,c] := by
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [canonical,decode1,encode,and_assoc] <;> omega
  | 6 => simp [canonical,decode1,encode,sign]
  | 7 =>
    simp [canonical,decode1,encode]
    rw [← and_assoc,sign,and_comm,eq_comm (a := c)]
  | 8 | 9 =>
    simp only [canonical,decide_eq_true_eq,width,decode1,Option.map_eq_some_iff]
    constructor
    · rintro ⟨k,h,e⟩; exact ⟨_,⟨k,h,rfl⟩, by simp [encode,e]⟩
    · rintro ⟨_,⟨k,h,rfl⟩,eq⟩; exact ⟨k,h,by simpa [encode] using eq⟩
  | _+10 => simp [canonical,decode1]

def records : List Nat → Bool
  | [] => true
  | op::a::b::c::tail => canonical op a b c && records tail
  | _ => false

theorem records_iff : ∀ ws, records ws = true ↔ ∃ code, decodeAll ws = some code ∧ assemble code = ws
  | [] => by simp [records,decodeAll,assemble]
  | [_] | [_,_] | [_,_,_] => by simp [records,decodeAll]
  | op::a::b::c::tail => by
    rw [records,Bool.and_eq_true,canonical_iff,records_iff tail]
    constructor
    · rintro ⟨⟨i,hi,ei⟩,⟨is,hs,es⟩⟩
      refine ⟨i::is,by simp [decodeAll,hi,hs],?_⟩
      change encode i ++ assemble is = _
      rw [ei,es]; rfl
    · rintro ⟨code,h,e⟩
      rw [decodeAll] at h
      cases hi : decode1 op a b c <;> rw [hi] at h
      · contradiction
      rename_i i
      cases hs : decodeAll tail <;> simp [hs] at h
      rename_i is
      subst code
      change encode i ++ assemble is = _ at e
      obtain ⟨x,y,z,w,eq⟩ := encode_eq i
      rw [eq] at e
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl,rest⟩ := e
      exact ⟨⟨i,rfl,eq⟩,⟨is,rfl,rest⟩⟩

end FormLang.Stage2.PrefixCheck
