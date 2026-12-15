import FormLang.Architecture.ServicePlatformSerialResult
import FormLang.Architecture.ServicePlatformSerialSuffix
import FormLang.Architecture.ServicePlatformTerminalRun

/-! The three serial phases read disjoint, adjacent parts of one device
stream. Neither the completed machine nor its DMA replies depend on the
future of that stream. No eventual readiness premise. -/
namespace FormLang.Architecture.ServicePlatformSerialTransfer
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open ServicePlatformTerminalRun (run)
open ServicePlatformSerialSuffix (path bounds sound)

variable {ram : Bytes} {scratch : St} {gf lsr other : Nat → Nat} {s : Schedule}
  {last : Batch} {t : Tenant} {f n g l i : Nat} {r : End} {u : S} {replies : List ServiceDma.Reply}

theorem rows (ok : ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r)
    (agree : ∀ k, k < r.first.reads+r.second.reads → other k = lsr k) :
    ServicePlatformFinalRun.run ram scratch gf other s last t f n g l = some r := by
  simp only [ServicePlatformFinalRun.run,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok ⊢
  obtain ⟨⟨row,b,pc,cpu,m,rs⟩,first,irq,delivery,⟨second,final⟩,lastRow,rfl⟩ := ok
  change ∀ k, k < row.reads + second.reads → other k = lsr k at agree
  have shift : ∀ k, k < second.reads → other (row.reads+k) = lsr (row.reads+k) :=
    fun k lt => agree _ (Nat.add_lt_add_left lt _)
  exact ⟨_, ServicePlatformSerialResult.transfer first (fun k lt => agree k (by omega)),
    irq,delivery,(second,final),(ServicePlatformSerialRow.exact lastRow
      (other := fun k => other (row.reads+k)) shift l).trans (ite_eq_left rfl),rfl⟩

theorem cut (ok : ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r)
    (pre : Path lsr (start r) u i) (agree : ∀ k, k < u.reads → other k = lsr k) :
    ServicePlatformFinalRun.run ram scratch gf other s last t f n g l = some r ∧
    Path other (start r) u i :=
  ⟨rows ok (fun k lt => agree k (Nat.lt_of_lt_of_le lt (bounds pre).1)), path pre agree⟩

theorem complete (ok : run ram scratch gf lsr s last t f n g l i = some (u,replies))
    (agree : ∀ k, k < u.reads → other k = lsr k) :
    run ram scratch gf other s last t f n g l i = some (u,replies) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok ⊢
  obtain ⟨r,prior,v,lastStep,rfl,rfl⟩ := ok
  obtain ⟨pre,pc,event⟩ := sound lastStep
  obtain ⟨prior',pre'⟩ := cut prior pre agree
  refine ⟨r,prior',v,?_,rfl,rfl⟩
  simp [ServicePlatformDoneStop.attempt,pre'.exec,guard,pc,event]

#print axioms rows
#print axioms cut
#print axioms complete
end FormLang.Architecture.ServicePlatformSerialTransfer
