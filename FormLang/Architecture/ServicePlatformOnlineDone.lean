import FormLang.Architecture.ServicePlatformOnlineStop
import FormLang.Architecture.ServicePlatformDoneStop

/-! Stop at the first projected DONE exit, keeping the unused fuel. -/
namespace FormLang.Architecture.ServicePlatformOnlineDone
open BootSerialReturn (S)
open ServicePlatformDoneStep (step)
open ServicePlatformDoneStop (attempt)
open ServicePlatformHandlerRun (run)

private def goal (s : S) : Bool :=
  s.pc == 0x10106a && s.log.getLast? == some (.wr 0xf4 16)

def finish (lsr : Nat → Nat) (fuel : Nat) (s : S) : Option (S × Nat) :=
  ServicePlatformOnlineStop.seek (step lsr) goal fuel s

variable {lsr : Nat → Nat} {fuel i left : Nat} {s u : S}

private theorem runs : ServicePlatformDoneStep.run lsr i s = run (step lsr) i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [ServicePlatformDoneStep.run, run, funext @ih]

private theorem accepted : attempt lsr i s = some u ↔ run (step lsr) i s = some u ∧ goal u = true := by
  unfold attempt
  rw [runs]
  cases run (step lsr) i s with
  | none => simp
  | some v =>
    by_cases h : v.pc = 0x10106a ∧ v.log.getLast? = some (.wr 0xf4 16)
    · simp [guard,h,goal] <;> grind only
    · simp [guard,h,goal]
      constructor
      · intro e; contradiction
      · grind only

theorem sound (ok : finish lsr fuel s = some (u,left)) :
    ∃ i, fuel = i + left ∧ attempt lsr i s = some u := by
  obtain ⟨i,e,p,d⟩ := ServicePlatformOnlineStop.sound ok
  exact ⟨i,e,accepted.mpr ⟨p,d⟩⟩

theorem hit (ok : attempt lsr i s = some u) (prior : ∀ j, j < i → attempt lsr j s = none)
    (rest : Nat) : finish lsr (i + rest) s = some (u,rest) := by
  obtain ⟨p,d⟩ := accepted.mp ok
  refine ServicePlatformOnlineStop.hit p d ?_ rest
  intro j lt v q g
  cases ((prior j lt).symm.trans (accepted.mpr ⟨q,g⟩))

theorem first : finish lsr fuel s = some (u,left) ↔
    ∃ i, fuel = i + left ∧ attempt lsr i s = some u ∧
      ∀ j, j < i → attempt lsr j s = none := by
  constructor
  · intro ok
    obtain ⟨i,rfl,a⟩ := sound ok
    refine ⟨i,rfl,a,?_⟩
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro lt
      cases e : attempt lsr j s with
      | none => rfl
      | some v =>
        have early := hit e (fun k h => ih k h (Nat.lt_trans h lt)) (i - j + left)
        rw [show j + (i - j + left) = i + left by omega,ok] at early
        have := (Prod.mk.inj (Option.some.inj early)).2
        omega
  · rintro ⟨i,rfl,a,b⟩
    exact hit a b left

/-- At offset two the live image can contain EB FE (jump to self), not HLT. -/
private def loop : S :=
  { pc := 0x10106a, log := [.wr 0xf4 16], x := { m := {
      reg := fun _ => 0, mem := fun _ => 0xfeeb0000, cr3 := 0,
      tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 } } }

theorem repeated (lsr : Nat → Nat) : ∃ v, step lsr v = some v ∧
    attempt lsr 1 v = some v ∧ finish lsr 1 v ≠ some (v,0) := by
  refine ⟨loop,rfl,rfl,?_⟩
  rw [show finish lsr 1 loop = some (loop,1) from rfl]
  simp

#print axioms finish
#print axioms sound
#print axioms hit
#print axioms first
#print axioms repeated
end FormLang.Architecture.ServicePlatformOnlineDone
