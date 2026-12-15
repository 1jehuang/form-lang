import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformPaidReads
import FormLang.Architecture.ServicePlatformSerialSuffix

/-! Replay both dispatches and a done prefix using only the serial reads consumed. -/
namespace FormLang.Architecture.ServicePlatformPaidTransfer
open BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformFinalRun (End)
open ServicePlatformDoneLive (start)
open ServicePlatformDoneStep (Path)
open ServicePlatformSerialSuffix (path bounds)

variable {ram : Bytes} {scratch : St} {gf lsr other : Nat → Nat} {s : Schedule}
  {last : Batch} {t : Tenant} {f n g l i : Nat} {r : End} {u : S}

private theorem replay {b m x} (ok : ServicePlatformPaidRun.accept lsr b m x n = some u)
    (agree : ∀ k, k < u.reads → other k = lsr k) :
    ServicePlatformPaidRun.accept other b m x n = some u := by
  simp only [ServicePlatformPaidRun.accept, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at ok ⊢
  obtain ⟨v,dispatch,w,guarded,rfl⟩ := ok
  exact ⟨_,ServicePlatformPaidReads.transfer dispatch (fun k _ => agree k),w,guarded,rfl⟩

theorem rows (ok : ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l = some r)
    (agree : ∀ k, k < r.first.reads+r.second.reads → other k = lsr k) :
    ServicePlatformPaidRun.run ram scratch gf other s last t f n g l = some r := by
  simp only [ServicePlatformPaidRun.run,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok ⊢
  obtain ⟨⟨x,a,rs⟩,initial,one,first,⟨y,e⟩,again,two,second,rfl⟩ := ok
  change ∀ k, k < one.reads + two.reads → other k = lsr k at agree
  exact ⟨_,initial,one,replay first (fun k lt => agree k (by omega)),_,again,two,
    replay second (other := fun k => other (one.reads+k))
      (fun k lt => agree _ (Nat.add_lt_add_left lt _)),rfl⟩

theorem cut (ok : ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l = some r)
    (pre : Path lsr (start r) u i) (agree : ∀ k, k < u.reads → other k = lsr k) :
    ServicePlatformPaidRun.run ram scratch gf other s last t f n g l = some r ∧
    Path other (start r) u i :=
  ⟨rows ok (fun k lt => agree k (Nat.lt_of_lt_of_le lt (bounds pre).1)), path pre agree⟩

#print axioms rows
#print axioms cut
end FormLang.Architecture.ServicePlatformPaidTransfer
