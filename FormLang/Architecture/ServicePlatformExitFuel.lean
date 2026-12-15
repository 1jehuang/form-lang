import FormLang.Architecture.ServicePlatformExitSerial

namespace FormLang.Architecture.ServicePlatformExitFuel
open BootSerialReturn BootSerialAccess

-- Keep specialization from moving window construction into the recursive step.
@[nospecialize] private def rowAttempt (lsr : Nat → Nat) (c : Nat → Option (BootSerialReturn.Op × Nat))
    (n : Nat) (s : S) : Option S :=
  match n with
  | 0 => if s.pc = outer.ra then some s else none
  | j+1 => match c s.pc with
    | none => none
    | some (op,len) => rowAttempt lsr c j (BootSerialReturn.exec lsr op len s)

/-- Accept exactly the fuel that ends at the outer return address. -/
def attempt (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (n : Nat) (s : S) : Option S :=
  -- Expand ServicePlatformExitSerial.code m here because Lean eta-expands
  -- the imported definition to two arguments, rebuilding all blocks per PC.
  let c := BootSerialReturn.window
    (BootSerialReturn.nats (ServiceLoader.block m 0x100383 138))
    (BootSerialReturn.nats (ServiceLoader.block m 0x101010 33))
    (BootSerialReturn.nats (ServiceLoader.block m 0x101031 19))
  rowAttempt lsr c n s

theorem exact_run {lsr m n s t} : attempt lsr m n s = some t ↔
    BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) s t n ∧ t.pc = outer.ra := by
  change rowAttempt lsr (ServicePlatformExitSerial.code m) n s = some t ↔ _
  constructor
  · induction n generalizing s with
    | zero =>
      rw [rowAttempt]
      split
      · next pc => intro h; cases h; exact ⟨.refl _, pc⟩
      · simp
    | succ n ih =>
      rw [rowAttempt]
      split
      · simp
      · next op len dec =>
          intro h
          obtain ⟨run, pc⟩ := ih h
          exact ⟨.step dec run, pc⟩
  · rintro ⟨run, pc⟩
    induction run with
    | refl => rw [rowAttempt, ite_eq_left pc]
    | step dec _ ih => rw [rowAttempt, dec]; exact ih pc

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
