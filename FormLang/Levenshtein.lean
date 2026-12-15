import FormLang.Levenshtein.Schedule
import FormLang.Levenshtein.VerticalCall
import FormLang.Levenshtein.VerticalRelease
import FormLang.Levenshtein.WindowMemory
import Lean.Meta.Basic
import Lean.Util.CollectAxioms

/-! Public distance and schedule functions, the AVX2 register-block generator
and the separate SysV leaf. The certified resources of these interfaces cannot
be added together or treated as CPU cycles. No experiment imports here. -/
namespace FormLang.Levenshtein

theorem distance_optimal (m n : Nat) :
    Optimal (distanceIface m n) Grid.spec (Grid.rows m) := (distanceFn m n).optimal

theorem schedule_optimal : Optimal Schedule.iface Schedule.spec Schedule.body :=
  Schedule.schedule.optimal

theorem vertical_optimal (l : Vertical.Layout) : Optimal Hardware.LogicBlock.iface
    (Hardware.LogicBlock.emits (Vertical.Correct l)) (Hardware.LogicBlock.emit (Vertical.code l)) :=
  (Vertical.generator l).optimal

/-- Packaged in Lean only. Publication still requires independent policy approval. -/
def verticalBlock (l : Vertical.Layout) : Runtime.Program (VerticalRelease.contract l) :=
  ⟨Vertical.bytes l, VerticalRelease.certifyBlock l⟩

/-- Complete callable leaf, including VMOVDQU and RET. Not a certificate for its caller. -/
def verticalCall : Runtime.Program VerticalCall.policy :=
  ⟨VerticalCall.bytes, VerticalCall.certificate⟩

-- Fail the normal build if a release root acquires a solver trust axiom,
-- a placeholder, or a nonstandard postulate. This also checks the Fn values
-- themselves, not only their type-level cost statements.
open Lean in
run_meta do
  let roots := #[``distanceFn, ``distance_optimal, ``distance_cost, ``runDistance_eq,
    ``Schedule.schedule, ``schedule_optimal, ``Schedule.runNine_spec,
    ``MyersOracle.nine, ``MyersOracle.window_cover, ``MyersUnary.unary,
    ``Hardware.Avx2Logic.roundtrip, ``Hardware.Avx2Logic.roundtrip3,
    ``Hardware.IntelSDM.PackedLogic.exact_bytes, ``Hardware.IntelSDM.PackedLogic.exact_trace,
    ``Hardware.LogicBlock.roundtrip_block, ``Hardware.LogicBlock.run_assembled,
    ``WindowMemory.read_resolves, ``WindowMemory.reject_full_row,
    ``Vertical.generator, ``vertical_optimal, ``Vertical.executed, ``Vertical.cell_bit,
    ``VerticalRelease.contract, ``VerticalRelease.certifyBlock, ``verticalBlock,
    ``VerticalRelease.reject_padding, ``VerticalRelease.no_runtime_upgrade,
    ``Hardware.Avx2Leaf.roundtrip, ``Hardware.Avx2Leaf.attempts_exact,
    ``Hardware.Avx2Leaf.invoke_ok, ``Hardware.YmmMemory.readback,
    ``Vertical.callable_minimum, ``VerticalCall.policy, ``VerticalCall.certificate,
    ``VerticalCall.literal, ``VerticalCall.costs, ``VerticalCall.cell_bit,
    ``VerticalCall.masks_valid, ``VerticalCall.masks_preserved, ``VerticalCall.reject_larger,
    ``VerticalCall.no_runtime_upgrade, ``verticalCall]
  for root in roots do
    for ax in ← collectAxioms root do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected dependency {ax} in {root}"

end FormLang.Levenshtein
