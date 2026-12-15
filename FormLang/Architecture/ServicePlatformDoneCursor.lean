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

theorem agree (h : Complete ram x scratch gf retire p k j s last t r) {n : Nat}
    (c : ServicePlatformQueue.cursor lsr B (r.first.reads + r.second.reads)
      (Receipt.banner true) = some n) :
    n = j ∧ r.first.reads + r.second.reads + 15 ≤ j ∧
      j ≤ r.first.reads + r.second.reads + 15 * B := by
  have full := h.checked.cursor
  change ServicePlatformQueue.cursor lsr B 0
    (ServicePlatformFinalReply.rows r ++ Receipt.banner true) = some j at full
  rw [ServicePlatformQueue.append, ServicePlatformFinalReply.cursor h, Option.bind_some] at full
  exact ⟨Option.some.inj (c.symm.trans full), ServicePlatformConsole.bounds full⟩

#print axioms reads
#print axioms agree
end FormLang.Architecture.ServicePlatformDoneCursor
