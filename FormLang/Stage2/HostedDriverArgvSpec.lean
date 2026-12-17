import FormLang.Stage2.HostedDriverRun
import FormLang.Stage2.HostPortExpr
import FormLang.Stage2.LinuxSeedSource

/-! Slot 22, ordinary ELF arguments at `options`. The table scan is a
separate path. Only the first byte of each positional operand is inspected
here. Full path placement and validity remain obligations of later users. -/
namespace FormLang.Stage2.HostedDriver

structure Operand (m : Mem) (p : Nat) : Prop where
  lo : 100000 ≤ p
  hi : p < 200000
  nonempty : m p ≠ 0
  nondash : m p ≠ 45

theorem Operand.ne_zero {m : Mem} {p : Nat} (h : Operand m p) : p ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 100000) h.lo)

/-- The five release-option words are the only zeroed memory required.
In particular the audit word 79 is not read or cleared in this segment. -/
structure Argv (s : St) : Prop where
  argc : s.mem 0 = 3
  src : Operand s.mem (s.mem 2)
  out : Operand s.mem (s.mem 3)
  controls : ∀ i, 131 ≤ i → i ≤ 135 → s.mem i = 0
  endPos : s.regs R.p = 300000 + (LinuxSeed.resourceWords LinuxSeed.hostText).length
  status : s.mem 64 = 1

/-- The complete effects of lines 50 and 60 through 64. -/
def argvMem (m : Mem) (len : Nat) : Mem :=
  let a := Isa.upd (Isa.upd (Isa.upd m 8814 len) 3000 10) 3001 32
  Isa.upd (Isa.upd (Isa.upd a 3002 45) 3003 62) 3004 32

theorem argvMem_frame (m : Mem) (len i : Nat) (off : i ≠ 8814) (away : i < 3000 ∨ 3004 < i) :
    argvMem m len i = m i := by
  simp only [argvMem, Isa.upd, ite_eq_right off]
  repeat rw [ite_eq_right (by omega)]

theorem Operand.argvMem {m : Mem} {p : Nat} (h : Operand m p) (len : Nat) :
    Operand (HostedDriver.argvMem m len) p := by
  have lo := h.lo
  have eq := argvMem_frame m len p (by omega) (.inr (by omega))
  exact ⟨h.lo, h.hi, eq ▸ h.nonempty, eq ▸ h.nondash⟩

structure ArgvResult (s t : St) : Prop where
  normal : Normal t
  src : t.regs R.src = s.mem 2
  out : t.regs R.out = s.mem 3
  kind : t.regs R.kind = 0
  mode : t.regs R.mode = 0
  status : t.mem 64 = 1
  mem : t.mem = argvMem s.mem (LinuxSeed.resourceWords LinuxSeed.hostText).length

namespace ArgvResult
variable {s t : St}

theorem frame (h : ArgvResult s t) (i : Nat) (off : i ≠ 8814) (away : i < 3000 ∨ 3004 < i) :
    t.mem i = s.mem i := by
  rw [h.mem]
  exact argvMem_frame _ _ _ off away

theorem audit (h : ArgvResult s t) : t.mem 79 = s.mem 79 :=
  h.frame 79 (by decide) (.inl (by decide))

theorem release (h : ArgvResult s t) : t.mem 131 = s.mem 131 :=
  h.frame 131 (by decide) (.inl (by decide))

theorem bounded (h : ArgvResult s t) (ram : HostPort.Bounded s.mem)
    (small : (LinuxSeed.resourceWords LinuxSeed.hostText).length < 2^64) : HostPort.Bounded t.mem := by
  rw [h.mem]
  have a := ((ram.upd 8814 small).upd 3000 (v := 10) (by decide)).upd 3001 (v := 32) (by decide)
  exact ((a.upd 3002 (by decide)).upd 3003 (by decide)).upd 3004 (by decide)

end ArgvResult
end FormLang.Stage2.HostedDriver
