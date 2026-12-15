import FormLang.Architecture.ServicePlatformPaidSafety

/-! The coordinator ties each additional 80 to a separate 80-step voluntary run.
This instruction subtotal excludes startup, delivery, guest execution and switching.
It is not a wall-clock bound. -/
namespace FormLang.Architecture.ServicePlatformVoluntaryCharge
open Backend.X64 BootByteWalk Hardware
open ServicePlatformDma (Schedule Batch)
open BootSerialReturn (S)

variable {ram : Bytes} {lsr : Nat → Nat} {s : Schedule} {last : Batch}
  {k f n g l i : Nat} {u : S} {rs : List ServiceDma.Reply}

theorem price (p : ServicePlatformPaidSafety.Safe ram lsr s last k f n g l i u rs) :
    80+80+n+l+i = 27018+3*u.reads ∧ 27375 ≤ 80+80+n+l+i := by
  rw [Nat.add_assoc (80+80) n l, Nat.add_assoc (80+80) (n+l) i]
  refine ⟨?_, Nat.add_le_add_left p.lower (80+80)⟩
  rw [p.subtotal, ← Nat.add_assoc]

theorem ready (p : ServicePlatformPaidSafety.Safe ram lsr s last k f n g l i u rs)
    (h : u.reads = 119) : 80+80+n+l+i = 27375 := by
  rw [(price p).1, h]

#print axioms price
#print axioms ready
end FormLang.Architecture.ServicePlatformVoluntaryCharge
