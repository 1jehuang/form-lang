import FormLang.Stage2.ImportsGuestPublish

/-!
# Nonoverlapping byte transfers in the resolver

The three source loops `copy_sys`, `request` and `copy_request` use the
same four commands with different registers and continuation suffixes.
The cursor equation below ties the loop to an actual label, never to an
assumed machine transition. Only the written region is clobbered.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs SelfHost SelfHost.Stage1

namespace Copy
abbrev Reg := Fin 19

def tail (i k : Reg) (l : Label) (q : Cursor) : Cursor :=
  .branch ⟨.reg i, .lt, .reg k⟩ l.bytes :: q

def block (i j k : Reg) (l : Label) (q : Cursor) : Cursor :=
  .scalar (.store (.reg j) (.load (.reg i))) ::
  .scalar (.assign j (.bin (.reg j) .add (.lit 1))) ::
  .scalar (.assign i (.bin (.reg i) .add (.lit 1))) :: tail i k l q

structure Moved (s t : St) (i j : Reg) (xs : Cells) : Prop where
  read : t.regs i = s.regs i + xs.length
  out : t.regs j = s.regs j + xs.length
  regs : ∀ r, r ≠ i → r ≠ j → t.regs r = s.regs r
  data : At t.mem (s.regs j) xs
  same : ∀ a, a < s.regs j ∨ t.regs j ≤ a → t.mem a = s.mem a

private def one (s : St) (i j : Reg) :=
  let t := store s (s.regs j) (s.mem (s.regs i))
  let u := setReg t j (s.regs j + 1)
  setReg u i (u.regs i + 1)

variable {s t u : St} {i j k : Reg} {l : Label} {q : Cursor} {c : Nat} {xs : Cells}

private theorem first (diff : i ≠ j) (read : s.mem (s.regs i) = c) : Moved s (one s i j) i j [c] := by
  refine ⟨?_,?_,?_,At_cons.mpr ⟨?_,At_nil _ _⟩,?_⟩
  · simp [one,setReg,store,diff]
  · simp [one,setReg,Ne.symm diff]
  · intro r hi hj; simp [one,setReg,store,hi,hj]
  · exact (ite_eq_left rfl).trans read
  · intro a away
    have out : (one s i j).regs j = s.regs j + 1 := by simp [one,setReg,Ne.symm diff]
    exact ite_eq_right (by omega)

private theorem Moved.cons (a : Moved s t i j [c]) (b : Moved t u i j xs) : Moved s u i j (c :: xs) := by
  have step : t.regs j = s.regs j + 1 := a.out
  refine ⟨?_,?_,fun r x y => (b.regs r x y).trans (a.regs r x y),At_cons.mpr ⟨?_,?_⟩,?_⟩
  · rw [b.read,a.read,List.length_singleton,List.length_cons]; omega
  · rw [b.out,step,List.length_cons]; omega
  · rw [b.same _ (.inl (by omega))]; exact (At_cons.mp a.data).1
  · rw [←step]; exact b.data
  · intro p away
    have := b.out
    rw [b.same _ (by omega),a.same _ (by omega)]

/-- Forward copy with source strictly above destination. -/
theorem run (code : l.cursor = block i j k l q) (diff : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ne : xs ≠ []) (input : At s.mem (s.regs i) xs) (stop : s.regs k = s.regs i + xs.length)
    (apart : s.regs j + xs.length ≤ s.regs i) :
    ∃ t, Run l.cursor s q t ∧ Moved s t i j xs := by
  induction xs generalizing s with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨read,data⟩ := At_cons.mp input
    have path : Run l.cursor s (tail i k l q) (one s i j) := by
      rw [code]; exact Run.store (Run.assign (Run.assign Run.refl))
    have a := first diff read
    have p : (one s i j).regs i = s.regs i + 1 := a.read
    have out : (one s i j).regs j = s.regs j + 1 := a.out
    have last := a.regs k ki kj
    rw [List.length_cons] at stop apart
    by_cases empty : cs = []
    · subst cs
      rw [List.length_nil] at stop
      have endp : ¬ (one s i j).regs i < (one s i j).regs k := by omega
      exact ⟨_,path.trans (Run.no (decide_eq_false endp) Run.refl),a⟩
    · have positive := List.length_pos_iff.mpr empty
      have more : (one s i j).regs i < (one s i j).regs k := by omega
      have rest : At (one s i j).mem ((one s i j).regs i) cs := by
        rw [p]; exact At_frame data fun _ _ _ => a.same _ (by omega)
      obtain ⟨t,run,b⟩ := ih empty rest (by omega) (by omega)
      exact ⟨t,path.trans (Run.yes (l := l) (decide_eq_true more) run),a.cons b⟩

end Copy
end FormLang.Stage2.ImportsGuest
