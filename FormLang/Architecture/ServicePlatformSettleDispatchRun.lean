import FormLang.Architecture.ServicePlatformSettleDispatchStep
import FormLang.Architecture.ServicePlatformSettleRun

/-! Extend the settlement runner only at unclaimed PCs. -/
namespace FormLang.Architecture.ServicePlatformSettleDispatchRun
open BootSerialReturn (S)
open ServicePlatformSettleStep (atPC)

def step (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : S) : Option S :=
  (ServicePlatformSettleRun.step lsr m s).orElse fun _ =>
    if 0x100640 ≤ s.pc ∧ s.pc < 0x100689 then
      (ServicePlatformStep.step s.pc s.x).map fun (pc,x) => atPC s x pc
    else ServicePlatformHandlerStep.decode (ServicePlatformSettleDispatchDecode.fetch m)
      ServicePlatformSettleDispatchStep.act s

abbrev run (lsr : Nat → Nat) (m : BootByteWalk.Bytes) := ServicePlatformHandlerRun.run (step lsr m)

variable {lsr : Nat → Nat} {m : BootByteWalk.Bytes} {n k : Nat} {s t u : S}

theorem trans (a : run lsr m n s = some t) (b : run lsr m k t = some u) :
    run lsr m (n+k) s = some u := ServicePlatformHandlerRun.trans a b

theorem extend (p : ServicePlatformSettleRun.run lsr m n s = some t) :
    run lsr m n s = some t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    rw [ServicePlatformSettleRun.run, ServicePlatformHandlerRun.run] at p
    cases eq : ServicePlatformSettleRun.step lsr m s with
    | none => rw [eq] at p; contradiction
    | some v =>
      rw [eq] at p
      have one : step lsr m s = some v := by simp only [step,eq]; rfl
      rw [run,ServicePlatformHandlerRun.run,one]
      exact ih (s := v) p

private theorem free (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : S)
    (pc : (0x100310 ≤ s.pc ∧ s.pc ≤ 0x100337) ∨
      (0x100640 ≤ s.pc ∧ s.pc < 0x100689) ∨ s.pc = 0x101044) :
    ServicePlatformSettleRun.step lsr m s = none := by
  have miss : ServicePlatformExitSerial.code m s.pc = none := by
    cases h : ServicePlatformExitSerial.code m s.pc with
    | none => rfl
    | some p =>
      obtain ⟨op,len⟩ := p
      have := ServicePlatformHandlerRange.serial h
      omega
  simp only [ServicePlatformSettleRun.step, ServicePlatformHandlerStep.step]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ServicePlatformHandlerStep.decode,miss,
    ite_eq_right (by omega), ServicePlatformHandlerStep.decode, ServicePlatformSettleDecode.fetch,
    ite_eq_right (by omega)]
  rfl

theorem caller (lsr : Nat → Nat) (p : ServicePlatformSettleDispatchStep.Path m s t n) :
    run lsr m n s = some t := by
  apply ServicePlatformHandlerRun.lift p
  intro a op len f
  have pc : 0x100310 ≤ a.pc ∧ a.pc < 0x100337 := by
    unfold ServicePlatformSettleDispatchDecode.fetch at f
    split at f
    · assumption
    contradiction
  simp only [step,free lsr m a (by omega),ite_eq_right (show ¬ (0x100640 ≤ a.pc ∧ a.pc < 0x100689) by omega),
    ServicePlatformHandlerStep.decode,f]
  rfl

theorem native {pc x q y} (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (t : S)
    (path : ServicePlatformStep.Steps (fun p _ => 0x100640 ≤ p ∧ p < 0x100689) pc x q y n) :
    run lsr m n (atPC t x pc) = some (atPC t y q) := by
  induction path with
  | refl => rfl
  | @cons pc x b z _ _ _ guard eq _ ih =>
    have one : step lsr m (atPC t x pc) = some (atPC t z b) := by
      have miss := free lsr m (atPC t x pc) (.inr (.inl guard))
      simp only [step,miss]
      change (if 0x100640 ≤ pc ∧ pc < 0x100689 then _ else _) = _
      rw [ite_eq_left guard]
      simp only [atPC,eq]
      rfl
    rw [run,ServicePlatformHandlerRun.run,one]
    exact ih

theorem stop (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : S)
    (pc : s.pc = 0x100337 ∨ s.pc = 0x101044) : step lsr m s = none := by
  rw [step, free lsr m s (by omega), ite_eq_right (by omega), ServicePlatformHandlerStep.decode,
    ServicePlatformSettleDispatchDecode.fetch, ite_eq_right (by omega)]
  rfl

#print axioms stop
#print axioms trans
#print axioms extend
#print axioms caller
#print axioms native
end FormLang.Architecture.ServicePlatformSettleDispatchRun
