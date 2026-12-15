import FormLang.Architecture.ServicePlatformExitSerial

namespace FormLang.Architecture.ServicePlatformExitFuel
open BootSerialReturn BootSerialAccess

/-- Accept exactly the fuel that ends at the outer return address. -/
def attempt (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (n : Nat) (s : S) : Option S :=
  match n with
  | 0 => if s.pc = outer.ra then some s else none
  | k+1 => match ServicePlatformExitSerial.code m s.pc with
    | none => none
    | some (op,len) => attempt lsr m k (BootSerialReturn.exec lsr op len s)

theorem exact_run {lsr m n s t} : attempt lsr m n s = some t ↔
    BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) s t n ∧ t.pc = outer.ra := by
  constructor
  · induction n generalizing s with
    | zero =>
      rw [attempt]
      split
      · next pc => intro h; cases h; exact ⟨.refl _, pc⟩
      · simp
    | succ n ih =>
      rw [attempt]
      split
      · simp
      · next op len dec =>
          intro h
          obtain ⟨run, pc⟩ := ih h
          exact ⟨.step dec run, pc⟩
  · rintro ⟨run, pc⟩
    induction run with
    | refl => rw [attempt, ite_eq_left pc]
    | step dec _ ih => rw [attempt, dec]; exact ih pc

private theorem terminal (m : BootByteWalk.Bytes) :
    ServicePlatformExitSerial.code m outer.ra = none := rfl

theorem unique {lsr m n s t n' t'} (h : attempt lsr m n s = some t)
    (h' : attempt lsr m n' s = some t') : t = t' ∧ n = n' := by
  obtain ⟨run, pc⟩ := exact_run.mp h
  obtain ⟨run', pc'⟩ := exact_run.mp h'
  clear h h'
  induction run generalizing n' with
  | refl =>
    cases run' with
    | refl => exact ⟨rfl,rfl⟩
    | step dec _ => rw [pc, terminal] at dec; contradiction
  | step dec _ ih =>
    cases run' with
    | refl => rw [pc', terminal] at dec; contradiction
    | step dec' rest =>
      rw [dec] at dec'
      cases dec'
      obtain ⟨eq, fuel⟩ := ih pc rest
      exact ⟨eq, congrArg Nat.succ fuel⟩

#print axioms exact_run
#print axioms unique
end FormLang.Architecture.ServicePlatformExitFuel
