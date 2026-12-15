import FormLang.Architecture.ServicePlatformFinal

/-! The executed rows exclude the modeled DONE suffix. Release checks the
whole observation for equality, not authenticity. -/
namespace FormLang.Architecture.ServicePlatformFinalReply
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformDma (Schedule Batch)
open ServicePlatformFinalRun (End)
open ServicePlatformFinalConsole (stream)
open ServicePlatformFinal (Complete)
open ServicePortLog (writes)

def rows (r : End) := writes r.first.log ++ writes r.second.log

variable {ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch}
  {t : Sys.KBootPages.Tenant} {r : End}
  (h : Complete ram x scratch gf retire p k j s last t r)

include h

private theorem size : (stream r.first r.second).length = 119 := by
  rw [h.checked.wire]
  exact Receipt.wire_length _ _

theorem length : (rows r).length = 104 := by
  have n := size h
  change (rows r ++ Receipt.banner true).length = 119 at n
  rw [List.length_append, show (Receipt.banner true).length = 15 from rfl] at n
  omega

theorem cursor : ServicePlatformQueue.cursor lsr B 0 (rows r) =
    some (r.first.reads + r.second.reads) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := h.chain
  have second := ServicePlatformQueue.shift lsr B p.a.t.reads 0 (writes r.second.log)
  rw [Nat.add_zero, b.cursor] at second
  rw [rows, ServicePlatformQueue.append, a.cursor, Option.bind_some, a.matchesReads, second]
  rfl

theorem release : ServiceCertificate.released staged 33 (stream r.first r.second) =
    some (some 42, some 255) :=
  ServicePlatformRun.release.mpr ⟨rfl,h.checked.wire,rfl,rfl⟩

theorem refused {status bs} (diff : status ≠ 33 ∨ bs ≠ stream r.first r.second) :
    ServiceCertificate.released staged status bs = none := by
  cases eq : ServiceCertificate.released staged status bs with
  | none => rfl
  | some pair =>
    obtain ⟨a,d⟩ := pair
    obtain ⟨code,bytes,_,_⟩ := ServicePlatformRun.release.mp eq
    exact False.elim (diff.elim (· code) (· (bytes.trans h.checked.wire.symm)))

theorem «prefix» (status i : Nat) (lt : i < 119) :
    ServiceCertificate.released staged status ((stream r.first r.second).take i) = none := by
  apply refused h
  right
  intro eq
  have n := congrArg List.length eq
  rw [List.length_take, size h] at n
  omega

#print axioms length
#print axioms cursor
#print axioms release
#print axioms refused
#print axioms «prefix»
end FormLang.Architecture.ServicePlatformFinalReply
