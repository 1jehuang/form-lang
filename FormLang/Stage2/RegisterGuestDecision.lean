import FormLang.Stage2.RegisterGuestMalformed
import FormLang.Stage2.RegisterGuestReject
import FormLang.Stage2.RegisterGuestNative
import FormLang.Stage2.NamedMode

/-!
# The actual assembler decides both source languages

The two independent byte grammars are disjoint. Their disjoint union is a
specification, not a second call: the host reads only the two physical
status words and, on success, the indicated RAM slices. The rejection
case distinguishes a nonzero vector split from a published artifact.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxExec (State Window Entry stage view Steps returnIP)
open LinuxSeed (verify address imageBase)
open NamedScalar (sysA)
open NamedParse (Bytes)
open SelfHost (At)
open Simd.Relocation (Row)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {xs ws text : Bytes}
  {p : NamedControl.Program} {q : NamedVector.Program} {code : List Isa.Instr} {n a : Nat}
variable {s t u : St}

/-- Desired output in terms of the two previously verified algorithms. -/
def translation (xs : Bytes) : Option (Bytes × Bytes) :=
  match NamedControl.translate xs with
  | some cs => some ([],cs)
  | none => NamedVector.translate xs

theorem translation_iff : translation xs = some (ws,text) ↔
    ∃ code, Produced xs ws code ∧ text = sysA code := by
  constructor
  · unfold translation
    cases sel : NamedControl.translate xs with
    | some cs =>
      obtain ⟨p,h,rfl⟩ := NamedControl.translate_iff.mp sel
      rintro ⟨⟩; exact ⟨_,.inl ⟨_,h,rfl,rfl⟩,rfl⟩
    | none =>
      intro got
      obtain ⟨q,h,rfl,rfl⟩ := NamedVector.translate_iff.mp got
      exact ⟨_,.inr ⟨_,h,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,(⟨p,scalar,rfl,rfl⟩|⟨q,vector,rfl,rfl⟩),rfl⟩
    · rw [translation,NamedControl.translate_iff.mpr ⟨_,scalar,rfl⟩]
    · have miss : NamedControl.translate xs = none := by
        apply Option.eq_none_iff_forall_ne_some.mpr
        intro _ ok
        obtain ⟨_,h,_⟩ := NamedControl.translate_iff.mp ok
        exact NamedMode.admitted_disjoint h vector
      rw [translation,miss]; exact vector.published

private theorem no_vector (no : ¬∃ p, NamedVector.Parsed xs p) : (NamedVector.status xs).1 = 0 := by
  apply NamedVector.prefix_zero.mpr
  rintro ⟨q,src,_⟩; exact no ⟨q,src⟩

private theorem split_zero (src : NamedControl.Parsed xs p) : (NamedVector.status xs).1 = 0 :=
  no_vector fun ⟨_,h⟩ => NamedMode.disjoint src h

theorem reject (visible : ∀ c ∈ xs, c ≠ 0) (input : At s.mem 524288 (xs ++ [0]))
    (bad : translation xs = none) :
    ∃ t, Run B.entry s B.halt t ∧ t.mem 524285 = (NamedVector.status xs).1 ∧ t.mem 524287 = 0 := by
  have none : ∀ ws code, ¬Produced xs ws code := by
    intro ws code good
    have ok : translation xs = some (ws,sysA code) := translation_iff.mpr ⟨_,good,rfl⟩
    rw [bad] at ok; contradiction
  by_cases scalar : ∃ p, NamedControl.Parsed xs p
  · obtain ⟨_,src⟩ := scalar
    obtain ⟨_,path,h,k⟩ := reject_scalar src input (fun ok => none _ _ (.inl ⟨_,ok,rfl,rfl⟩))
    exact ⟨_,path,h.trans (split_zero src).symm,k⟩
  by_cases vector : ∃ q, NamedVector.Parsed xs q
  · obtain ⟨_,src⟩ := vector
    exact reject_vector src input (fun ok => none _ _ (.inr ⟨_,ok,rfl,rfl⟩))
  obtain ⟨_,path,h,k⟩ := Body.syntax_reject visible input scalar vector
  exact ⟨_,path,h.trans (no_vector vector).symm,k⟩

structure Report (xs : Bytes) (m : Nat → Nat) : Prop where
  result : packet m = translation xs
  split : m 524285 = (NamedVector.status xs).1
  total : m 524287 = (translation xs).elim 0 (fun pair => (pair.1 ++ pair.2).length)
  rows : ∀ ⦃ws code⦄, Produced xs ws code → At m 10000 (Isa.assemble code)


theorem Produced.unique {ws' : Bytes} {more : List Isa.Instr} (h : Produced xs ws code)
    (g : Produced xs ws' more) : ws = ws' ∧ code = more := by
  have one := (translation_iff (xs := xs) (ws := ws) (text := sysA code)).mpr ⟨_,h,rfl⟩
  have two := (translation_iff (xs := xs) (ws := ws') (text := sysA more)).mpr ⟨_,g,rfl⟩
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj (one.symm.trans two))
  have same := (NamedScalar.parse_sysA code).symm.trans
    ((congrArg Front.parse eq).trans (NamedScalar.parse_sysA more))
  cases same; exact ⟨rfl,rfl⟩

theorem Produced.report (h : Produced xs ws code) (out : Emit.Finished ws (sysA code) code t) :
    Report xs t.mem := by
  have yes : translation xs = some (ws,sysA code) := translation_iff.mpr ⟨_,h,rfl⟩
  refine ⟨out.packet.trans yes.symm,?_,by rw [yes]; exact out.total,?_⟩
  · rw [out.split]
    rcases h with ⟨_,ok,rfl,_⟩|⟨_,ok,rfl,_⟩
    · exact (split_zero ok.1).symm
    · rw [ok.status]
  · intro _ _ other
    obtain ⟨rfl,rfl⟩ := h.unique other
    exact out.rows

theorem Report.rejected {m : Nat → Nat} (bad : translation xs = none)
    (split : m 524285 = (NamedVector.status xs).1) (total : m 524287 = 0) : Report xs m := by
  refine ⟨(packet_zero total).trans bad.symm,split,by rw [bad]; exact total,?_⟩
  intro ws code good
  have eq : translation xs = some (ws,sysA code) := translation_iff.mpr ⟨_,good,rfl⟩
  rw [bad] at eq; contradiction

theorem decision (visible : ∀ c ∈ xs, c ≠ 0) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.halt t ∧ Report xs t.mem := by
  cases eq : translation xs with
  | none =>
    obtain ⟨_,path,h,k⟩ := reject visible input eq
    exact ⟨_,path,Report.rejected eq h k⟩
  | some pair =>
    obtain ⟨ws,text⟩ := pair
    obtain ⟨_,good,_⟩ := translation_iff.mp eq
    obtain ⟨_,path,out⟩ := good.assemble input
    exact ⟨_,path,good.report out⟩

theorem Report.published {m : Nat → Nat} (r : Report xs m) :
    m 524287 ≠ 0 ↔ ∃ ws code, Produced xs ws code := by
  rw [r.total]
  constructor
  · intro h
    cases eq : translation xs with
    | none => rw [eq] at h; contradiction
    | some pair =>
      obtain ⟨_,_⟩ := pair
      obtain ⟨_,src,_⟩ := translation_iff.mp eq
      exact ⟨_,_,src⟩
  · rintro ⟨ws,code,src⟩
    rw [(translation_iff (xs := xs) (ws := ws) (text := sysA code)).mpr ⟨_,src,rfl⟩]
    change (ws ++ sysA code).length ≠ 0
    simp [sysA]

end FormLang.Stage2.RegisterGuest
