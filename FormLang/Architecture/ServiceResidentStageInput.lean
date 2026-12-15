import FormLang.Architecture.ServiceResidentWitnessImage

/-! Interface at the *fall-through* of the two successful ledger stores,
PC 0x11e6cb. These are the remaining live-ins, not a purported execution
of the guards, payment, or packet ingress. The slot is packed, not a word
per byte. In particular no content of the staging array is an input. -/
namespace FormLang.Architecture.ServiceResidentStage
open Backend.X64 Sys.KService ServiceResidentWitnessElf
open BootPair (token)

structure Paid (i : Nat) (q : Request) (x : XSt) : Prop where
  test : x.r 10 = q.code.length
  len : x.r 11 = q.code.length
  packet : x.r 1 = 0x11c103 + 271*i
  slot : i < 16
  small : q.code.length ≤ 256
  arg : Scrub.Low.byte x (x.r 1 + 9) = q.input.toNat
  code : ∀ j (hj : j < q.code.length), Scrub.Low.byte x (x.r 1 + 12 + j) = q.code[j].toNat

/-- SysV stack *before* CALL. Account for the return word and callee
scratch below RSP, and all three controller spills at or above it. -/
structure Ready (x : XSt) : Prop where
  source : ServicePilotFrameMachine.Source resident x
  peer : x.m.mem (token false + 16) = token true
  vector : x.m.mem 0x117000 = 129
  lo : 0x117020 + 120 ≤ x.r RSP
  hi : x.r RSP + 48 ≤ 0x11b020
  align : x.r RSP % 16 = 0

/-- For example, stores into the bank or packet slots do not need a fresh
page-table, token, vector or stack witness. -/
theorem Ready.transport {x y : XSt} (h : Ready x) (sp : y.r RSP = x.r RSP)
    (keep : ∀ a, a ≤ 0x117000 → y.m.mem a = x.m.mem a) : Ready y := by
  refine ⟨h.source.transport ?_ (keep _ (by decide)), (keep _ (by decide)).trans h.peer,
    (keep _ (by decide)).trans h.vector, sp ▸ h.lo, sp ▸ h.hi, sp ▸ h.align⟩
  intro a cell
  have := ServicePilotTableRun.cell_range cell
  exact keep a (by omega)

end FormLang.Architecture.ServiceResidentStage
