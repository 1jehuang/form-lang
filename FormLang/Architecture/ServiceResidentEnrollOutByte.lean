import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core} {n : Nat}

private theorem loadRange {a n lo hi : Nat} (span : lo ≤ a ∧ a+n = hi)
    (bound : hi < 2^64) (pos : 0 < n) :
    lo ≤ prev ((a+1)%2^64) ∧ prev ((a+1)%2^64) < hi := by
  rw [Nat.mod_eq_of_lt (show a+1 < 2^64 by omega)]
  unfold prev
  omega

private theorem finish (st d : Status) (i cx limit done loop : Nat) (f : Bool)
    (bound : limit < 2^64) (endPtr : c.r8 + n = limit) (pos : 0 < n) :
    let p := (c.r8+1)%2^64
    let b := Prime.image c.base.m.mem (prev p)
    let last := p == limit
    let out := {c with r8 := p, sent := c.sent ++ [b.toNat.toUInt8]}
    let live := Prime.image c.base.m.mem c.r8
    Trail st d 0 (if last then point out done i b.toNat cx 0x3f8 last f
      else point out loop i b.toNat cx 0x3f8 last f)
      (point {c with r8 := c.r8+1, sent := c.sent ++ [live]}
        (if n = 1 then done else loop) i live.toNat cx 0x3f8 (n == 1) f) := by
  dsimp only
  have cmp : (c.r8+1 == limit) = (n == 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  rw [Nat.mod_eq_of_lt (show c.r8+1 < 2^64 by omega), cmp,
    show prev (c.r8+1) = c.r8 by unfold prev; omega]
  simp only [show ∀ b : UInt8, b.toNat.toUInt8 = b by simp, beq_iff_eq]
  split <;> rfl

/-- Both transmit loops read live memory at the predecessor of the bumped R8. -/
theorem tx_byte (t : Text c.base.m.mem) (q : Field) (tx : q.tx = true) (st d : Status)
    (i : Nat) (span : q.Span c n) (pos : 0 < n) :
    Path st d q.length c q.transfer i (q.move c (q.data c d)) (q.after n) i := by
  intro ax cx dx z f
  refine ⟨(Prime.image c.base.m.mem c.r8).toNat, cx, 0x3f8, n == 1, f, ?_⟩
  cases q with
  | mask | epoch | fuel => contradiction
  | ready =>
    refine logStep (at_11e391 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e395 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e39a t) rfl (by decide) rfl
      (Or.inl (loadRange (a := c.r8) (hi := 0x1007cd) span (by decide) pos)) ?_
    refine logStep (at_11e39f t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3a0 t) rfl (by decide) rfl trivial ?_
    let p := (c.r8+1)%2^64
    let b := Prime.image c.base.m.mem (prev p)
    change Trail st d 1 (point {c with r8 := p, sent := c.sent ++ [b.toNat.toUInt8]}
      0x11e3a7 i b.toNat cx 0x3f8 (p == 0x1007cd) f) _
    refine logStep (at_11e3a7 t) rfl (by decide) rfl trivial ?_
    dsimp only [act, point]
    rw [show jump (0x11e3a7 + 6) true 140 = 0x11e321 by decide]
    exact finish (c := c) (n := n) st d i cx 0x1007cd 0x11e3ad 0x11e321 f (by decide) span.2 pos
  | echo =>
    refine logStep (at_11e3dc t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3e0 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3e5 t) rfl (by decide) rfl
      (Or.inr (loadRange (a := c.r8) (hi := 0x11b410) span (by decide) pos)) ?_
    refine logStep (at_11e3ea t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3eb t) rfl (by decide) rfl trivial ?_
    let p := (c.r8+1)%2^64
    let b := Prime.image c.base.m.mem (prev p)
    change Trail st d 1 (point {c with r8 := p, sent := c.sent ++ [b.toNat.toUInt8]}
      0x11e3f2 i b.toNat cx 0x3f8 (p == 0x11b410) f) _
    refine logStep (at_11e3f2 t) rfl (by decide) rfl trivial ?_
    exact finish (c := c) (n := n) st d i cx 0x11b410 0x11e3f4 0x11e3b3 f (by decide) span.2 pos

#print axioms tx_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
