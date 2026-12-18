/-! The shared memory layout and ring invariant do not depend on how programs are built. -/
namespace FormLang.Sys.Kernel

/-- Current tenant pointer. -/
def CUR : Nat := 60
/-- Tenant table base. -/
def TT : Nat := 64
/-- Record address of tenant `i`. -/
def rec (i : Nat) : Nat := TT + 4 * i

/-- Well-formed ring of `N` tenants: each record's `next` points at the next one. -/
def Ring (N : Nat) (mem : Nat → Nat) : Prop := ∀ i, i < N → mem (rec i + 3) = rec ((i + 1) % N)

end FormLang.Sys.Kernel
