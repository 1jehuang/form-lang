import FormLang.Stage2.RegisterGuestSafeScanFrame

/-! Establish the assembler's scan bounds without assuming a NUL frame.
The span loop either stops safely or discovers a real sentinel inside the
window. The fixed keyword stores and root clear precede any trie access. -/
namespace FormLang.Stage2.RegisterGuest.Safety
open Lexing

private def Scan := ∀ {stop} {t : St},
  Bounds stop (t.regs R.p) (t.regs R.heap) (t.regs R.cursor) 0 t.mem → Guard B.scan t

variable {s : St} {stop : Nat}

private theorem initializeTrie (go : Scan) (src : Input stop s.mem) : Guard B.initialize_trie s := by
  have clean : Input stop (Isa.upd s.mem 5050 0) := src.frame fun _ _ ne => ite_eq_right ne
  have initial : Bounds stop 5000 2000000 1500000 0 (Isa.upd s.mem 5050 0) := by
    refine ⟨⟨clean,Forest.empty rfl,Nat.le_refl _,by decide,?_⟩,.inl (by decide),
      Nat.le_refl _,Nat.le_refl _,?_,?_⟩
    · intro j lo hi; omega
    · unfold Paid; omega
    · unfold Earned; omega
  refine .store (by reg_bounds) ?_
  iterate 5 refine .assign trivial ?_
  exact .label (go initial)

/-- This prefix invariant requires only the range and class of each
written character, not the parsing of the interned names. -/
private structure Written (stop k : Nat) (m : Nat → Nat) : Prop where
  src : Source stop m
  keys : ∀ p, 5000 ≤ p → p < k → KeyByte p (m p)

private theorem literal {a v : Fin (2^64)} {q : Cursor} {k : Nat}
    (h : Written stop k s.mem) (addr : a.val = k) (low : k < 5025) (ok : KeyByte k v.val)
    (tail : ∀ t, Written stop (k+1) t.mem → Guard q t) :
    Guard (.scalar (.store (.lit a) (.lit v)) :: q) s := by
  have bound : a.val < LinuxSeed.guestWords := by unfold LinuxSeed.guestWords; omega
  refine .store ⟨trivial,trivial,bound⟩ (tail _ ⟨h.src.frame ?_,?_⟩)
  · intro j lo hi
    exact ite_eq_right (show j ≠ a.val by omega)
  · intro j lo hi
    change KeyByte j (Isa.upd s.mem a.val v.val j)
    rw [addr,Isa.upd]
    split
    · subst j; exact ok
    · exact h.keys j lo (by omega)

private theorem endKeys (go : Scan) (h : Written stop 5025 s.mem) :
    Guard (B.keywords.drop 25) s := by
  refine .store (by reg_bounds) (initializeTrie go (stop := stop) ⟨h.src.frame ?_,?_,rfl⟩)
  · intro j lo hi
    exact ite_eq_right (show j ≠ 5025 by omega)
  · intro j lo hi
    change KeyByte j (Isa.upd s.mem 5025 0 j)
    rw [Isa.upd,ite_eq_right (by omega)]
    exact h.keys j lo hi

private theorem keywords (go : Scan) (src : Source stop s.mem) : Guard B.keywords s := by
  have h : Written stop 5000 s.mem := ⟨src,by intro p lo hi; omega⟩
  iterate 25
    refine literal h rfl (by decide) (by unfold KeyByte Space; decide) ?_
    intro t h
  exact endKeys go h

private theorem span {s : St} (go : Scan) (lo : 524288 ≤ s.regs R.p) (hi : s.regs R.p ≤ 655360)
    (ascii : ∀ p, 524288 ≤ p → p < s.regs R.p → s.mem p ≤ 127) : Guard B.span s := by
  refine .branch (l := .keywords) (by reg_bounds)
    (fun hit => keywords go ⟨lo,hi,of_decide_eq_true hit,ascii⟩) ?_
  intro _
  refine .check ⟨trivial,trivial⟩ (fun inside => .check (by reg_bounds) (fun word => ?_))
  have step : s.regs R.p < 655360 := Nat.lt_of_not_ge (of_decide_eq_false inside)
  have small : s.mem (s.regs R.p) ≤ 127 := Nat.le_of_not_lt (of_decide_eq_false word)
  refine .assign (by reg_bounds) (.jump (l := .span) (span go (Nat.le_succ_of_le lo) step ?_))
  intro p lower upper
  change p < s.regs R.p + 1 at upper
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ upper) with eq | lt
  · subst p; exact small
  · exact ascii p lower lt
termination_by 655360 - s.regs R.p
decreasing_by
  change 655360 - (s.regs R.p + 1) < _
  omega

theorem start (go : ∀ {stop} {t : St},
    Bounds stop (t.regs R.p) (t.regs R.heap) (t.regs R.cursor) 0 t.mem → Guard B.scan t)
    (s : St) : Guard B.entry s := by
  refine .store (by reg_bounds) (.store (by reg_bounds) (.assign trivial (.label
    (span go (Nat.le_refl _) (show 524288 ≤ 655360 by decide) ?_))))
  intro p lo hi
  change p < 524288 at hi
  omega

end FormLang.Stage2.RegisterGuest.Safety
