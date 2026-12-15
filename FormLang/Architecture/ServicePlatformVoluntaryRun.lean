import FormLang.Architecture.ServicePlatformVoluntaryStep
import FormLang.Architecture.ServicePlatformSettleDispatchRun
import FormLang.Architecture.ServicePlatformHandlerPart
import FormLang.Architecture.ServicePlatformHandlerStop

/-! The same PC runner as the paid handlers. Two previously undefined cases
are the validation block and the voluntary trace RET. No vector or decoded
branch decision is supplied to the runner. -/
namespace FormLang.Architecture.ServicePlatformVoluntaryRun
open Backend.X64 BootByteWalk
open BootSerialReturn (S jump)
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp start)
open ServicePlatformVoluntaryDecode (Op fetch)

def step (lsr : Nat → Nat) (m : Bytes) (s : S) : Option S :=
  (ServicePlatformSettleDispatchRun.step lsr m s).orElse fun _ =>
    if s.pc = 0x10040c then do
      guard (ServiceLoader.block m s.pc 1 == [0xc3])
      let (pc,x) ← ServicePlatformStep.popPC s.x
      return {s with pc,x}
    else ServicePlatformHandlerStep.decode (fetch m) ServicePlatformVoluntaryStep.act s

abbrev run (lsr : Nat → Nat) (m : Bytes) := ServicePlatformHandlerRun.run (step lsr m)

variable {lsr : Nat → Nat} {m : Bytes} {s t u : S} {n k : Nat}

theorem extend (p : ServicePlatformSettleDispatchRun.run lsr m n s = some t) :
    run lsr m n s = some t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    rw [ServicePlatformSettleDispatchRun.run, ServicePlatformHandlerRun.run] at p
    cases eq : ServicePlatformSettleDispatchRun.step lsr m s with
    | none => rw [eq] at p; contradiction
    | some v =>
      rw [eq] at p
      have one : step lsr m s = some v := by simp only [step,eq]; rfl
      rw [run, ServicePlatformHandlerRun.run, one]
      exact ih (s := v) p

theorem prior (p : ServicePlatformHandlerStep.run lsr m n s = some t) :
    run lsr m n s = some t :=
  extend (ServicePlatformSettleDispatchRun.extend (ServicePlatformSettleRun.extend p))

theorem trans (p : run lsr m n s = some t) (q : run lsr m k t = some u) :
    run lsr m (n+k) s = some u := ServicePlatformHandlerRun.trans p q

theorem ret {x : XSt} {pc : Nat} (lsr : Nat → Nat) (txt : ServicePlatformYieldText.Text m)
    (dest : Guest.RetAccess.destination x = some pc) :
    run lsr m 1 ⟨x,0x10040c,0,[]⟩ = some ⟨exec1 .ret x,pc,0,[]⟩ := by
  have miss : ServicePlatformSettleDispatchRun.step lsr m ⟨x,0x10040c,0,[]⟩ = none := by rfl
  rw [run, ServicePlatformHandlerRun.run]
  simp only [step, miss, Option.orElse_none, ↓reduceIte, txt.ret, ServicePlatformStep.popPC, dest]
  rfl

theorem stop (lsr : Nat → Nat) (m : Bytes) (s : S) (endPC : s.pc = 0x100337) :
    step lsr m s = none := by
  rw [step, ServicePlatformSettleDispatchRun.stop lsr m s (.inl endPC)]
  simp only [ServicePlatformHandlerStep.decode,fetch,endPC]
  rfl

theorem exact {n s t} (ok : run lsr m n s = some t) (endPC : t.pc = 0x100337) (j : Nat) :
    (∃ v, run lsr m j s = some v ∧ v.pc = 0x100337) ↔ j = n :=
  ServicePlatformHandlerStop.exactAt _ _ (stop lsr m) ok endPC j

#print axioms extend
#print axioms prior
#print axioms trans
#print axioms ret
#print axioms stop
#print axioms exact
end FormLang.Architecture.ServicePlatformVoluntaryRun
