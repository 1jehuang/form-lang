import FormLang.Experiments.X86PairSum
import FormLang.Hardware.Xps388H

/-! Input loads only, under the pair-sum recognizer's sequential slice interpretation.
No instruction fetch, stack read, speculation, or physical-cache traffic is included. -/
namespace FormLang.Experiments.XpsSumFootprint
open FormLang.SimdPairSum FormLang.Hardware.Xps388H

/-- Walk each input-load event individually, advancing the slice cursor. -/
def reads (addr byte : Nat) : List Load → Prop
  | [] => False
  | .one :: rest => (addr ≤ byte ∧ byte < addr + 8) ∨ reads (addr+8) byte rest
  | .pair :: rest => (addr ≤ byte ∧ byte < addr + 16) ∨ reads (addr+16) byte rest

theorem reads_exact (ls : List Load) (addr byte : Nat) :
    reads addr byte ls ↔ addr ≤ byte ∧ byte < addr + 8 * words ls := by
  induction ls generalizing addr with
  | nil => simp [reads, words]
  | cons l rest ih => cases l <;> simp only [reads, ih, words] <;> omega

/-- For any recognized complete symbol and valid nonwrapping input, the
addressed input lines are exactly this interval, even for an unaligned odd tail. -/
theorem linked_lines (bs : List UInt8) (hb : bs = X86PairSum.certifiedBytes)
    (xs : List UInt64) (addr : UInt64) (safe : addr.toNat + 8*xs.length ≤ 2^64) :
    ∃ r count, X86PairSum.interpret bs xs = some r ∧ r.value = xs.foldl (·+·) 0 ∧
      footprint64 addr (8*xs.length) = some count ∧ ∀ line,
      (∃ byte, reads addr.toNat byte r.loads ∧ byte / 64 = line) ↔
        addr.toNat/64 ≤ line ∧ line < addr.toNat/64 + count := by
  obtain ⟨r,hr,hv,hw,_⟩ := X86PairSum.linked bs hb xs
  refine ⟨r, footprint addr.toNat (8*xs.length), hr, hv, by simp [footprint64,safe], ?_⟩
  intro line
  simpa only [reads_exact, hw, touches, and_assoc] using
    (footprint_exact addr.toNat (8*xs.length) line)

end FormLang.Experiments.XpsSumFootprint
