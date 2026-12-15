import FormLang.Backend.X64GuestFetch

namespace FormLang.Architecture.ServicePlatformInitPC
open Backend.X64 Isa

def rip (base : Nat) (P : List XInstr) (p : Int) : Nat := base + bpos P p.toNat

/-- Modeled PC arithmetic only. The target need not be fetchable. -/
theorem successor {P p i x q} (base : Nat) (f : fetchX P p = some i) (a : next i p x = some q) :
    Guest.Fetch.byteNext ((rip base P p : Int) + blen i) x (withRel (relAt P p.toNat i) i) =
      some (rip base P q : Int) := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have sz : bpos P (p.toNat + 1) = bpos P p.toNat + blen i := by
    simp [bpos, List.take_add_one, f]
  have fall : (rip base P p : Int) + blen i = rip base P (p + 1) := by
    unfold rip
    rw [show (p + 1).toNat = p.toNat + 1 by omega, sz]
    omega
  have jump (o : Int) : (rip base P p : Int) + blen i +
      ((bpos P (p.toNat + o).toNat : Int) - bpos P (p.toNat + 1)) = rip base P (p + o) := by
    unfold rip
    rw [Int.toNat_of_nonneg hp, sz]
    omega
  cases i <;> simp only [next, Option.some.injEq, reduceCtorEq] at a
  case jmp => subst q; exact congrArg some (jump _)
  case jz =>
    subst q
    simp only [withRel, Guest.Fetch.byteNext, Option.some.injEq, relAt]
    split
    · exact jump _
    · exact fall
  all_goals subst q; exact congrArg some fall

end FormLang.Architecture.ServicePlatformInitPC
