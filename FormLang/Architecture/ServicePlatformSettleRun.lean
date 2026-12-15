import FormLang.Architecture.ServicePlatformSettleStep
import FormLang.Architecture.ServicePlatformHandlerStep

/-! One deterministic handler runner. It extends the old partial step only
    where it returned none. The two nested quota procedures are fetched and
    executed from live CPU memory, not from a decoded program argument. -/
namespace FormLang.Architecture.ServicePlatformSettleRun
open BootSerialReturn (S)
open ServicePlatformSettleStep (atPC)

def step (lsr : Nat → Nat) (m : BootByteWalk.Bytes) : S → Option S :=
  let old := ServicePlatformHandlerStep.step lsr m
  fun s => (old s).orElse fun _ =>
    if 0x117000 ≤ s.pc ∧ s.pc < 0x118000 then
      (ServicePlatformStep.step s.pc s.x).map fun (pc,x) => atPC s x pc
    else ServicePlatformHandlerStep.decode (ServicePlatformSettleDecode.fetch m)
      ServicePlatformSettleStep.act s

abbrev run (lsr : Nat → Nat) (m : BootByteWalk.Bytes) := ServicePlatformHandlerRun.run (step lsr m)

variable {lsr : Nat → Nat} {m : BootByteWalk.Bytes} {n k : Nat} {s t u : S}

theorem trans (a : run lsr m n s = some t) (b : run lsr m k t = some u) :
    run lsr m (n+k) s = some u := ServicePlatformHandlerRun.trans a b

theorem extend (p : ServicePlatformHandlerStep.run lsr m n s = some t) :
    run lsr m n s = some t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    rw [ServicePlatformHandlerStep.run, ServicePlatformHandlerRun.run] at p
    cases eq : ServicePlatformHandlerStep.step lsr m s with
    | none => rw [eq] at p; contradiction
    | some v =>
      rw [eq] at p
      have one : step lsr m s = some v := by simp only [step,eq]; rfl
      rw [run,ServicePlatformHandlerRun.run,one]
      exact ih (s := v) p

private theorem free (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : S)
    (pc : (0x100521 ≤ s.pc ∧ s.pc < 0x10063d) ∨ 0x117000 ≤ s.pc) :
    ServicePlatformHandlerStep.step lsr m s = none := by
  have miss : ServicePlatformExitSerial.code m s.pc = none := by
    cases h : ServicePlatformExitSerial.code m s.pc with
    | none => rfl
    | some p =>
      obtain ⟨op,len⟩ := p
      have := ServicePlatformHandlerRange.serial h
      omega
  simp only [ServicePlatformHandlerStep.step]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ServicePlatformHandlerStep.decode,miss]
  rfl

theorem caller (lsr : Nat → Nat) (p : ServicePlatformSettleStep.Path m s t n) :
    run lsr m n s = some t := by
  apply ServicePlatformHandlerRun.lift p
  intro a op len f
  have pc : 0x100521 ≤ a.pc ∧ a.pc < 0x10063d := by
    unfold ServicePlatformSettleDecode.fetch at f
    split at f
    · assumption
    contradiction
  simp only [step,free lsr m a (.inl pc),ite_eq_right (show ¬ (0x117000 ≤ a.pc ∧ a.pc < 0x118000) by omega),
    ServicePlatformHandlerStep.decode,f]
  rfl

theorem native {pc x q y} (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (t : S)
    (path : ServicePlatformStep.Steps (fun p _ => 0x117000 ≤ p ∧ p < 0x118000) pc x q y n) :
    run lsr m n (atPC t x pc) = some (atPC t y q) := by
  induction path with
  | refl => rfl
  | @cons pc x b z _ _ _ guard eq _ ih =>
    have one : step lsr m (atPC t x pc) = some (atPC t z b) := by
      have miss := free lsr m (atPC t x pc) (.inr guard.1)
      simp only [step,miss]
      change (if 0x117000 ≤ pc ∧ pc < 0x118000 then _ else _) = _
      rw [ite_eq_left guard]
      simp only [atPC,eq]
      rfl
    rw [run,ServicePlatformHandlerRun.run,one]
    exact ih

#print axioms trans
#print axioms extend
#print axioms caller
#print axioms native
end FormLang.Architecture.ServicePlatformSettleRun
