import FormLang.Architecture.ServiceResidentGateKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

theorem effect {x : XSt} (g : Scheduler.Guard x) :
    let w := Scheduler.takeFlag x
    w.m.mem = X86.upd x.m.mem (flag x) 0 ∧ w.r 0 = row x ∧ w.r 2 = row x + 64 ∧
    w.r 5 = Scheduler.owner x ∧ w.r 9 = 0 ∧ w.cf = false ∧ w.zf = true ∧
    (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 5 → i ≠ 9 → w.r i = x.r i) := by
  have ready : x.m.mem (flag x) = 1 := g.set
  refine ⟨rfl, rfl, rfl, rfl, g.align, ?_, ?_, ?_⟩
  · change decide (x.m.mem (flag x) < 1) = false
    rw [ready]; decide
  · change decide (x.m.mem (flag x) = 1) = true
    exact decide_eq_true ready
  · intro i h0 h2 h5 h9
    simp only [Scheduler.takeFlag, taken, compared, chosen, checked, ranged, tested,
      cmp, touch, XSt.setM, XSt.set, XSt.r, X86.upd, h0, h2, h5, h9, ite_false]

#print axioms effect
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
