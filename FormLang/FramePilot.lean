import Std

namespace FormLang.FramePilot

abbrev Mem := Nat → UInt8

/-- DF=0: perform the reads and writes in ascending order, each read seeing
    all preceding writes. Addresses here are mathematical (non-wrapping). -/
def movsb (m : Mem) (s d : Nat) : Nat → Mem
  | 0 => m
  | n+1 => fun a => if a = d+n then movsb m s d n (s+n) else movsb m s d n a

private theorem movsb_spec (m : Mem) (s d n : Nat)
    (disjoint : s+n ≤ d ∨ d+n ≤ s) (a : Nat) :
    movsb m s d n a = if d ≤ a ∧ a < d+n then m (s+(a-d)) else m a := by
  induction n generalizing a with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have h : s+n ≤ d ∨ d+n ≤ s := by omega
    simp only [movsb, ih h]
    split <;> rename_i ha
    · subst a
      rw [ite_eq_right (show ¬ (d ≤ s+n ∧ s+n < d+n) by omega),
            ite_eq_left (show d ≤ d+n ∧ d+n < d+(n+1) by omega)]
      simp
    · by_cases hin : d ≤ a ∧ a < d+n
      · simp [hin, show d ≤ a ∧ a < d+(n+1) by omega]
      · simp [hin, show ¬ (d ≤ a ∧ a < d+(n+1)) by omega]

/-- The complete pilot instruction grammar: MOV ECX, imm32 (zero extending),
REP MOVSB, RET. Only the data-memory projection is modeled. Caller assumes
64-bit mode, DF=0, normal completion, readable source/return address,
writable destination disjoint from live stack/code, and no interference. -/
def execute (bytes : List UInt8) (m : Mem) (s d : Nat) : Option Mem :=
  match bytes with
  | [0xb9, a,b,c,e, 0xf3,0xa4,0xc3] =>
    some (movsb m s d (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*e.toNat))
  | _ => none

def certifiedBytes : List UInt8 := [0xb9,0,16,0,0,0xf3,0xa4,0xc3]

/-- A pointwise postcondition on *all* addresses, not a sample of the frame. -/
theorem linked_copy (bytes : List UInt8) (accepted : bytes = certifiedBytes)
    (m : Mem) (s d : Nat) (_srcRange : s+4096 ≤ 2^64) (_dstRange : d+4096 ≤ 2^64)
    (disjoint : s+4096 ≤ d ∨ d+4096 ≤ s) :
    execute bytes m s d = some (fun a => if d ≤ a ∧ a < d+4096 then m (s+(a-d)) else m a) := by
  subst bytes
  change some (movsb m s d 4096) = _
  exact congrArg some (funext (movsb_spec m s d 4096 disjoint))

end FormLang.FramePilot
