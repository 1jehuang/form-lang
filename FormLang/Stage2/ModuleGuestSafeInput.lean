import FormLang.Stage2.ModuleGuestSafeRules

/-! Facts carried out of the two-NUL validation pass. They describe both
input placements, and only words that later become control data. -/
namespace FormLang.Stage2.ModuleGuest.Safety

structure Region where
  base : Nat
  root : Nat
  last : Nat
  floor : 524288 ≤ base
  first : base < root
  second : root ≤ last
  width : last ≤ base + 786433
  cap : last ≤ 9286433
  away : last < 1048576 ∨ 8500000 ≤ base

structure Text (d : Region) (m : Nat → Nat) : Prop where
  imports : m (d.root-1) = 0
  localEnd : m d.last = 0
  ascii : ∀ i, d.base ≤ i → i < d.last → m i ≤ 127

structure Root (d : Region) (m : Nat → Nat) (last root line mode names terms heap : Nat) : Prop where
  text : Text d m
  null : m 5000 = 0
  start : m 5006 = d.base
  count : m 524285 = 0
  stop : last = d.last
  beginAt : root = d.root
  lo : d.root ≤ line
  hi : line ≤ d.last
  phase : mode = 0
  ns : names = 2100000
  ts : terms = 2900000
  empty : heap = 3700000

abbrev RootAt (d : Region) (s : St) := Root d s.mem (s.regs R.end) (s.regs R.root) (s.regs R.line)
  (s.regs R.mode) (s.regs R.names) (s.regs R.terms) (s.regs R.heap)

def RootEntry := ∀ {d : Region} {s : St}, RootAt d s → Guard B.row s

end FormLang.Stage2.ModuleGuest.Safety
