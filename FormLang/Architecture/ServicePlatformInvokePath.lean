import FormLang.Architecture.ServicePlatformInvokeDepth
import FormLang.Architecture.ServicePlatformInvokeData
import FormLang.Architecture.ServicePlatformInvokeQuiet
import FormLang.Architecture.ServicePlatformInvokePush
import FormLang.Architecture.ServicePlatformInvokeRead

/-! Simulate any finite paired wrapper prefix from its actual CALL state.
Each fetch starts at the live byte PC. The same operand bounds justify the
fresh data walks and the warm register projection, even on taken jumps. -/
namespace FormLang.Architecture.ServicePlatformInvokePath
open Backend.X64 Sys.KService ServicePlatformInvokeStep
open BootByteWalk (Bytes)
open Backend.X64ShippedPaired (staged_paired)
open Guest.Fetch (rip)

variable {t : Sys.KBootPages.Tenant} {b : ByteArray} {q : Request} {x y z : XSt} {m : Bytes}
  {p j : Int} {i : XInstr} {k n : Nat}

theorem effect (input : PairedService.Input b t q) (e : Guest.Low.Wrapper.Entry b t q x)
    (pre : XSteps Invoke.program 0 x p y k) (f : fetchX Invoke.program p = some i)
    (a : next i p y = some j) (h : Live y m t) : Effect i y m t := by
  obtain ⟨st,stn,ldz⟩ := ServicePlatformInvokeDepth.legal f
  cases i <;> try exact ServicePlatformInvokeQuiet.quiet h rfl
  case st => exact False.elim (st _ _ rfl)
  case stn => exact False.elim (stn _ _ _ rfl)
  case ldz => exact False.elim (ldz _ _ _ rfl)
  case ret => contradiction
  case ld =>
    obtain ⟨_,r⟩ := ServicePlatformInvokeData.load input (e.body input) pre f
    exact ServicePlatformInvokeRead.load h input r
  case push =>
    obtain ⟨nr,fit,lo,hi,al⟩ := ServicePlatformInvokeDepth.push e pre f
    exact ServicePlatformInvokePush.push h nr fit lo hi al
  case pop =>
    obtain ⟨nr,lo,hi,al⟩ := ServicePlatformInvokeDepth.pop e pre f
    exact ServicePlatformInvokeRead.pop h nr lo hi al

theorem step_eq (f : fetchX Invoke.program p = some i) (a : next i p x = some j)
    (h : Live x m t) (eff : Effect i x m t) :
    ∃ u, step (rip p) x m = some (rip j,exec1 i x,u) ∧ Live (exec1 i x) u t ∧ Keeps m u t := by
  obtain ⟨u,actEq,live,keep⟩ := eff
  have addr := (Guest.Fetch.successor staged_paired (Guest.Fetch.instruction staged_paired t f) a).1
  refine ⟨u,?_,live,keep⟩
  simp only [step,h.fetch f,Option.bind_eq_bind,Option.bind_some,Int.natCast_add,addr,
    Int.natCast_nonneg,guard,↓reduceIte,pure,ServicePlatformInvokeQuiet.relocate,actEq,
    Int.toNat_natCast]

/-- A prior prefix supplies the invariants at an arbitrary starting cut.
Only the bytes from this cut are threaded through the remaining walk. -/
theorem along (input : PairedService.Input b t q) (e : Guest.Low.Wrapper.Entry b t q x)
    (pre : XSteps Invoke.program 0 x p y k) (h : Live y m t)
    (path : XSteps Invoke.program p y j z n) :
    ∃ u, run n (rip p) y m = some (rip j,z,u) ∧ Live z u t ∧ Keeps m u t := by
  induction path generalizing m k with
  | refl => exact ⟨m,rfl,h,fun _ _ => rfl⟩
  | step f a _ ih =>
    obtain ⟨u,first,live,now⟩ := step_eq f a h (effect input e pre f a h)
    obtain ⟨v,more,last,rest⟩ := ih (pre.trans (.one f a)) live
    refine ⟨v,?_,last,fun a off => (rest a off).trans (now a off)⟩
    rw [run,first]
    exact more

theorem every_prefix (input : PairedService.Input b t q) (e : Guest.Low.Wrapper.Entry b t q x)
    (h : Live x m t) (pre : XSteps Invoke.program 0 x p y k) :
    ∃ u, run k 0x200050 x m = some (rip p,y,u) ∧ Live y u t ∧ Keeps m u t ∧
      ∃ i, fetchX Invoke.program p = some i ∧ fetch (rip p) y u =
        some (withRel (relAt Invoke.program p.toNat i) i,blen i,u) := by
  obtain ⟨u,r,l,f⟩ := along input e .refl h pre
  obtain ⟨i,c⟩ := Guest.Fetch.every_prefix staged_paired t pre
  exact ⟨u,r,l,f,i,c.fetch,l.fetch c.fetch⟩

#print axioms effect
#print axioms step_eq
#print axioms along
#print axioms every_prefix
end FormLang.Architecture.ServicePlatformInvokePath
