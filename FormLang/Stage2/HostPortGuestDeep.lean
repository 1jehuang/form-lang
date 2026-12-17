import FormLang.Stage2.HostPortWindow

/-!
# Extra private stack bytes for returning Linux services

A mapping assumption only. No initialized cells or hypotheses about the
values of any registers. The CALL slot itself is covered by `Stack w`.
The length can be the actual printer count, the 248 bytes needed by
`invoke`, or a common upper bound. No contiguous physical page assumption.
-/
namespace FormLang.Stage2.HostPort
open LinuxSeed (hostBase hostWords)
open Hardware.MemoryAccess
open LinuxExec (bank)

/-- Canonical choice, observed only at successful translations. -/
def stackByte (w : Window) (a : Nat) := (check w.env .write a).toOption.getD 0

structure Deep (w : Window) (len : Nat) : Prop where
  room : hostBase + 8*hostWords ≤ w.sp-8-len
  maps : ∀ {a}, w.sp-8-len ≤ a → a < w.sp-8 → ∀ k, check w.env k a = .ok (stackByte w a)
  off : ∀ {a}, w.sp-8-len ≤ a → a < w.sp-8 → OffRAM w (stackByte w a)
  protectedSlots : ∀ {a}, w.sp-8-len ≤ a → a < w.sp-8 →
    stackByte w a ∉ w.ps w.sp ∧ stackByte w a ∉ w.ps (w.sp-8) ∧
      ∀ r, r ≤ 26 → stackByte w a ∉ w.ps (bank w.sp r)
  inj : ∀ {a b}, w.sp-8-len ≤ a → a < w.sp-8 → w.sp-8-len ≤ b → b < w.sp-8 →
    stackByte w a = stackByte w b → a = b

namespace Deep
variable {w : Window} {len n a : Nat} (d : Deep w len)

abbrev p (_d : Deep w len) (a : Nat) := stackByte w a

theorem read (lo : w.sp-8-len ≤ a) (hi : a < w.sp-8) :
    check w.env .read a = .ok (d.p a) := d.maps lo hi .read

theorem write (lo : w.sp-8-len ≤ a) (hi : a < w.sp-8) :
    check w.env .write a = .ok (d.p a) := d.maps lo hi .write

theorem deep (lo : w.sp-8-len ≤ a) (hi : a < w.sp-8) : Private w (d.p a) :=
  ⟨⟨a,Nat.le_trans d.room lo,hi,d.write lo hi⟩,d.protectedSlots lo hi⟩

include d in
theorem shorten (h : n ≤ len) : Deep w n := by
  have le : w.sp-8-len ≤ w.sp-8-n := by omega
  exact ⟨Nat.le_trans d.room le,fun lo => d.maps (Nat.le_trans le lo),
    fun lo => d.off (Nat.le_trans le lo),fun lo => d.protectedSlots (Nat.le_trans le lo),
    fun lo hi l => d.inj (Nat.le_trans le lo) hi (Nat.le_trans le l)⟩

end Deep
end FormLang.Stage2.HostPort
