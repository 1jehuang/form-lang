import FormLang.Stage2.NativeDecode
import FormLang.Stage2.NativePhysicalRun

/-! A scalar image is closed under its own control transfers. In particular,
no termination, source safety, or presumed decode at a prefix endpoint is
needed to prove that the next instruction exists. -/
namespace FormLang.Stage2.NativeFetch
open Isa Backend.Rv64 NativePhysical NativeDecode

/-- The inclusive upper endpoint is the halt instruction. -/
def Inside (C : List Instr) (pc : Int) : Prop := 0 ≤ pc ∧ pc ≤ start C C.length

theorem Inside.zero (C : List Instr) : Inside C 0 := by unfold Inside; omega

private theorem start_bound (C : List Instr) (k : Nat) : start C k ≤ start C C.length := by
  rw [start_len, start]
  have eq : (C.map rvLen).sum = ((C.take k).map rvLen).sum + ((C.drop k).map rvLen).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

private theorem destination {C k d o} (h : tgt C k d = .ok o) :
    Inside C (↑(start C k) + o) := by
  obtain ⟨_, _, offset⟩ := tgt_ok h
  have := start_bound C ((k : Int) + d).toNat
  unfold Inside
  omega

private theorem straight {b chunk} (ok : lowerB b = .ok chunk) : ∀ i ∈ chunk, isSeq i = true := by
  cases b with
  | li => rw [(lowerB_li ok).2.2]; exact liS_seq _ _ _
  | add => rw [(lowerB_add ok).2.2.2]; simp [isSeq]
  | sub => rw [(lowerB_sub ok).2.2.2]; simp [isSeq]
  | ld => rw [(lowerB_ld ok).2.2]; simp [isSeq]
  | st => rw [(lowerB_st ok).2.2]; simp [isSeq]
  | fence => cases ok; simp [isSeq]
  | ldw | stw => cases ok

private theorem chunk_next {C k a chunk} {j : Nat} {i u q} (ok : lowerI C k a = .ok chunk)
    (room : start C k + chunk.length ≤ start C C.length) (hit : chunk[j]? = some i)
    (advance : next i (↑(start C k + j)) u = some q) : Inside C q := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  cases a with
  | basic b =>
    rw [next_seq (straight (b := b) ok i (List.mem_of_getElem? hit)), Option.some.injEq] at advance
    unfold Inside
    omega
  | bz r d =>
    obtain ⟨_, o, target, rfl⟩ := lowerI_bz ok
    have : j = 0 := by simp at lt; omega
    subst j
    cases hit
    rw [Nat.add_zero, next, Option.some.injEq] at advance
    subst q
    split
    · exact destination target
    · unfold Inside; simp only [List.length_singleton] at room; omega
  | jmp d =>
    obtain ⟨o, target, rfl⟩ := lowerI_jmp ok
    have : j = 0 := by simp at lt; omega
    subst j
    cases hit
    rw [Nat.add_zero, next, Option.some.injEq] at advance
    exact advance ▸ destination target

/-- Locate the current expansion by stripping whole preceding chunks, never
assuming that the PC points at the beginning of a source instruction. -/
private theorem from_next {C k rest xs} {j : Nat} {i u q} (suffix : C.drop k = rest)
    (ok : lowerFrom C k rest = .ok xs) (hit : xs[j]? = some i)
    (advance : next i (↑(start C k + j)) u = some q) : Inside C q := by
  induction rest generalizing k xs j with
  | nil =>
    cases ok
    cases j with
    | zero => cases hit; cases advance
    | succ => cases hit
  | cons a rest ih =>
    simp only [lowerFrom, bind, Except.bind] at ok
    split at ok; · cases ok
    rename_i chunk emit
    split at ok; · cases ok
    rename_i tail lower
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst xs
    have first : (C.drop k)[0]? = some a := by rw [suffix]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at first
    obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp first
    have width : start C (k+1) = start C k + chunk.length := by
      rw [start_succ C hk, eq, lowerI_len emit]
    by_cases short : j < chunk.length
    · rw [List.getElem?_append_left short] at hit
      exact chunk_next emit (width ▸ start_bound C (k+1)) hit advance
    · rw [List.getElem?_append_right (by omega)] at hit
      have skip : C.drop (k+1) = rest := by rw [← List.drop_drop, suffix]; rfl
      rw [show start C k + j = start C (k+1) + (j-chunk.length) by omega] at advance
      exact ih skip lower hit advance

/-- Sequential and both taken and untaken branch PCs remain in the image,
even for arbitrary register contents. Canonical LUI decoding preserves `next`. -/
theorem next_inside {C xs pc i u q} (ok : lowerA C = .ok xs)
    (hit : fetchR (xs.map canonical) pc = some i) (advance : next i pc u = some q) :
    Inside C q := by
  unfold fetchR at hit
  split at hit
  · rename_i pos
    rw [List.getElem?_map, Option.map_eq_some_iff] at hit
    obtain ⟨_, original, rfl⟩ := hit
    rw [next_canonical] at advance
    apply from_next (C := C) (k := 0) (rest := C) (by rfl) ok original (u := u)
    rw [show start C 0 = 0 by rfl, Nat.zero_add, Int.toNat_of_nonneg pos]
    exact advance
  · cases hit

theorem Inside.hit {C xs pc} (h : Inside C pc) (ok : lowerA C = .ok xs) :
    ∃ i, fetchR (xs.map canonical) pc = some i := by
  obtain ⟨_, pre, layout, len⟩ := lowerFrom_layout C C 0 xs ok
  rw [← start_len] at len
  have lt : pc.toNat < (xs.map canonical).length := by
    rw [List.length_map, layout, List.length_append, List.length_singleton]
    unfold Inside at h
    omega
  exact ⟨_, by rw [fetchR, ite_eq_left h.1, List.getElem?_eq_getElem lt]⟩

theorem Inside.prefix {C xs pc u m q v b n} (h : Inside C pc) (ok : lowerA C = .ok xs)
    (path : RamRun (xs.map canonical) pc u m q v b n) : Inside C q := by
  induction path with
  | refl => exact h
  | step hit advance _ _ ih => exact ih (next_inside ok hit advance)

end FormLang.Stage2.NativeFetch
