import FormLang.Architecture.ServicePlatformDoneLive

namespace FormLang.Architecture.ServicePlatformDoneCursor
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformFinal (Complete)
open ServicePlatformFinalRun (End)
open ServicePlatformDma (Schedule Batch)

variable {ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch}
  {t : Sys.KBootPages.Tenant} {r : End}

theorem reads (h : Complete ram x scratch gf retire p k j s last t r) :
    r.first.reads + r.second.reads = p.a.t.reads + p.d.t.reads := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := h.chain
  rw [a.matchesReads, b.matchesReads]

theorem agree_at {r : End} {lsr B j}
    (ok : ServicePlatformFinalConsole.Checked lsr B r.first r.second j)
    (cursor : ServicePlatformQueue.cursor lsr B 0 (ServicePlatformFinalReply.rows r) =
      some (r.first.reads + r.second.reads)) {n : Nat}
    (c : ServicePlatformQueue.cursor lsr B (r.first.reads + r.second.reads)
      (Receipt.banner true) = some n) :
    n = j ∧ r.first.reads + r.second.reads + 15 ≤ j ∧
      j ≤ r.first.reads + r.second.reads + 15 * B := by
  have full := ok.cursor
  change ServicePlatformQueue.cursor lsr B 0
    (ServicePlatformFinalReply.rows r ++ Receipt.banner true) = some j at full
  rw [ServicePlatformQueue.append, cursor, Option.bind_some] at full
  exact ⟨Option.some.inj (c.symm.trans full), ServicePlatformConsole.bounds full⟩

theorem agree (h : Complete ram x scratch gf retire p k j s last t r) {n : Nat}
    (c : ServicePlatformQueue.cursor lsr B (r.first.reads + r.second.reads)
      (Receipt.banner true) = some n) :
    n = j ∧ r.first.reads + r.second.reads + 15 ≤ j ∧
      j ≤ r.first.reads + r.second.reads + 15 * B :=
  agree_at h.checked (ServicePlatformFinalReply.cursor h) c

#print axioms agree_at
#print axioms reads
#print axioms agree
end FormLang.Architecture.ServicePlatformDoneCursor
