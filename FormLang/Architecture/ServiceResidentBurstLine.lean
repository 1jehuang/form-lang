import FormLang.Architecture.ServiceResidentBurstRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

variable {a h : Mark}

theorem unroll (path : Line a h) (lt : a.index < h.index) :
    ∃ e, Line a e ∧ e.index = a.index + 1 ∧
      Interrupt.drive 1 a.pc a.cpu = some (e.pc, e.cpu) ∧ Line e h := by
  obtain ⟨e, pre, idx, rest⟩ := path.split (a.index + 1) (Nat.le_succ _) lt
  refine ⟨e, pre, idx, ?_, rest⟩
  have run := pre.exec
  rw [idx, Nat.add_sub_cancel_left] at run
  exact run

theorem stationary (path : Line a h) (eq : h.index - a.index = 0) : h = a := by
  have run := path.exec
  rw [eq] at run
  have pair : (a.pc, a.cpu) = (h.pc, h.cpu) := Option.some.inj run
  have idx := Nat.le_antisymm (Nat.le_of_sub_eq_zero eq) path.order
  have restore := path.restore
  have credit := path.credit
  cases a
  cases h
  simp only [Prod.mk.injEq] at pair
  congr 1 <;> first | exact restore | exact credit | exact idx | exact pair.1.symm | exact pair.2.symm

#print axioms unroll
#print axioms stationary
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
