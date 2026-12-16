import FormLang.Architecture.ServiceResidentGateDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

theorem Text.frame {x y : XSt} (t : Text x.m.mem) (f : Scheduler.Frame x y) : Text y.m.mem := by
  refine ⟨Eq.trans ?_ t.body⟩
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [f.keep _ (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)]

theorem Guard.fits {x : XSt} (g : Scheduler.Guard x) : Fits x := by
  refine ⟨?_, Nat.lt_trans g.bound (by decide), fun _ _ _ => ?_⟩
  · rw [g.found]; decide
  · change (view x).mem ((view x).mem CUR + 64) < 2^64
    rw [g.set]; decide

theorem clear_at {x : XSt} (g : Scheduler.Guard x) :
    flag x = 0x600400 + 32 * Scheduler.owner x ∧ Scheduler.owner x < 16 ∧
    0x600400 ≤ flag x ∧ flag x < 0x600600 := by
  have := g.base
  have := g.bound
  have := g.align
  unfold flag row addr Sys.KReady.X64.base Scheduler.owner
  omega

#print axioms Text.frame
#print axioms Guard.fits
#print axioms clear_at
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
