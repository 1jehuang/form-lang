import FormLang.Stage2.RegisterGuestRun
import FormLang.Stage2.NamedParseLex
import FormLang.Stage1.Run

/-! The guest sees the first zero as the end of its input. It tests this
*before* the pointer limit. A nonzero cell at 655360 fails, while a NUL
there terminates a full-sized span. The prologue clears both publication
cells even on a failed guard, without touching the output buffer. -/
namespace FormLang.Stage2.RegisterGuest.Entry
open SelfHost SelfHost.Stage1 NamedParse

def reset (s : St) := store (store s 524285 0) 524287 0

def seek (s : St) (p : Nat) := setReg (reset s) R.p p

theorem enter (s : St) : Run B.entry s B.span (seek s 524288) :=
  Run.store (Run.store (Run.assign (Run.label Run.refl)))

theorem seek_mem (s : St) (p i : Nat) (lo : 524288 ≤ i) : (seek s p).mem i = s.mem i := by
  change Isa.upd (Isa.upd s.mem 524285 0) 524287 0 i = _
  rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]

variable {s : St} {p : Nat} {xs : Bytes}

private theorem advance (lo : 524288 ≤ p) (room : p < 655360)
    (pos : 0 < s.mem p) (ascii : s.mem p ≤ 127) :
    Run B.span (seek s p) B.span (seek s (p+1)) := by
  have nz : (seek s p).mem p ≠ 0 := by rw [seek_mem _ _ _ lo]; omega
  have small : ¬(seek s p).mem p > 127 := by rw [seek_mem _ _ _ lo]; omega
  refine Run.no (decide_eq_false nz) (Run.no (decide_eq_false (Nat.not_le.mpr room))
    (Run.no (decide_eq_false small) (Run.assign (Run.jump (l := .span) ?_))))
  have next : setReg (seek s p) R.p (p+1) = seek s (p+1) := by
    refine NamedScalar.State.ext ?_ rfl
    funext i
    by_cases h : i = R.p <;> simp [seek,setReg,h]
  change Run B.span (setReg (seek s p) R.p (p+1)) _ _
  rw [next]
  exact Run.refl

/-- A prefix proof does not inspect a subsequent byte or assume a NUL. -/
theorem walk (here : At s.mem p xs) (lo : 524288 ≤ p) (room : p + xs.length ≤ 655360)
    (bytes : ∀ c ∈ xs, 0 < c ∧ c ≤ 127) :
    Run B.span (seek s p) B.span (seek s (p + xs.length)) := by
  induction xs generalizing p with
  | nil => exact Run.refl
  | cons c cs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp here
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp bytes
    rw [List.length_cons] at room ⊢
    rw [show p + (cs.length + 1) = (p+1) + cs.length by omega]
    exact (advance lo (by omega) (hd.symm ▸ first.1) (hd.symm ▸ first.2)).trans
      (ih tl (by omega) (by omega) tail)

/-- Zero at the first position is also accepted by this guard. The lexer
and register declaration check, not `span`, reject an empty program. -/
theorem span (here : At s.mem 524288 (xs ++ [0])) (room : xs.length ≤ 131072)
    (bytes : ∀ c ∈ xs, 0 < c ∧ c ≤ 127) :
    Run B.entry s B.keywords (seek s (524288 + xs.length)) := by
  obtain ⟨data,sentinel⟩ := At_append.mp here
  have zero : (seek s (524288 + xs.length)).mem (524288 + xs.length) = 0 :=
    (seek_mem _ _ _ (by omega)).trans (At_cons.mp sentinel).1
  exact (enter s).trans ((walk data (by omega) (by omega) bytes).trans
    (Run.yes (l := .keywords) (decide_eq_true zero) Run.refl))

/-- A concrete offending cell, not a stipulated branch or parser failure. -/
structure Fault (m : Nat → Nat) (p : Nat) : Prop where
  nonzero : m p ≠ 0
  reason : p = 655360 ∨ 127 < m p

private theorem fault (lo : 524288 ≤ p) (hi : p ≤ 655360) (bad : Fault s.mem p) :
    Run B.span (seek s p) B.halt (seek s p) := by
  have mem := seek_mem s p p lo
  refine Run.no (decide_eq_false (show (seek s p).mem p ≠ 0 by rw [mem]; exact bad.nonzero)) ?_
  by_cases last : 655360 ≤ p
  · exact Run.yes (l := .halt) (decide_eq_true last) Run.refl
  · have high : 127 < (seek s p).mem p := by rw [mem]; exact bad.reason.resolve_left (by omega)
    exact Run.no (decide_eq_false last) (Run.yes (l := .halt) (decide_eq_true high) Run.refl)

private theorem reject_prefix (here : At s.mem p xs) (lo : 524288 ≤ p) (hi : p ≤ 655360)
    (nz : ∀ c ∈ xs, 0 < c) (bad : ¬(p + xs.length ≤ 655360 ∧ ∀ c ∈ xs, c ≤ 127)) :
    ∃ i, p ≤ i ∧ i < p + xs.length ∧ i ≤ 655360 ∧ Fault s.mem i ∧
      Run B.span (seek s p) B.halt (seek s i) := by
  induction xs generalizing p with
  | nil => exact (bad ⟨hi,by simp⟩).elim
  | cons c cs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp here
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp nz
    rw [List.length_cons] at bad ⊢
    by_cases stop : p = 655360 ∨ 127 < c
    · have fail : Fault s.mem p := ⟨by omega,by omega⟩
      exact ⟨p,(Nat.le_refl _),by omega,hi,fail,fault lo hi fail⟩
    have more : ¬(p+1 + cs.length ≤ 655360 ∧ ∀ x ∈ cs, x ≤ 127) := by
      intro valid
      exact bad ⟨by omega,List.forall_mem_cons.mpr ⟨by omega,valid.2⟩⟩
    obtain ⟨i,first,last,bound,fail,path⟩ := ih tl (by omega) (by omega) tail more
    exact ⟨i,by omega,by omega,bound,fail,
      (advance lo (by omega) (by omega) (by omega)).trans path⟩

/-- Any nonzero overlong or non-ASCII prefix suffices for rejection. No
assumption on the rest of RAM, including a final sentinel, is needed. -/
theorem reject (here : At s.mem 524288 xs) (nz : ∀ c ∈ xs, 0 < c)
    (bad : 131072 < xs.length ∨ ∃ c ∈ xs, 127 < c) :
    ∃ i, 524288 ≤ i ∧ i < 524288 + xs.length ∧ i ≤ 655360 ∧ Fault s.mem i ∧
      Run B.entry s B.halt (seek s i) ∧ (seek s i).mem 524285 = 0 ∧ (seek s i).mem 524287 = 0 := by
  have fail : ¬(524288 + xs.length ≤ 655360 ∧ ∀ c ∈ xs, c ≤ 127) := by
    rintro ⟨len,bytes⟩
    rcases bad with over | ⟨c,mem,high⟩
    · omega
    · exact Nat.not_le.mpr high (bytes c mem)
  obtain ⟨i,lo,hi,limit,reason,path⟩ := reject_prefix here (Nat.le_refl _) (by decide) nz fail
  exact ⟨i,lo,hi,limit,reason,(enter s).trans path,rfl,rfl⟩

end FormLang.Stage2.RegisterGuest.Entry
