import FormLang.Architecture.BootCacheWalk
import FormLang.Architecture.ServiceReuseChain

/-! Tenant switch and frame reuse for the two-tenant pilot.

Translation part (`X86.MSt` model of `BootCacheWalk`): starting from any
`Ready b t s` state of the previous tenant `t`, a `MOV CR3` that loads the
checked root of the other tenant, followed by any number of CPL3 loads, never
yields a successful translation onto a private frame of `t`, whether by a
stale TLB hit or a fresh walk.

Assumptions, all discharged or explicit in the statement:
* `selected`: the CR3 source register equals `jobCR3 b (peer t)`. The
  certificate fixes that value to `root (peer t) * 4096`, so bit 63 (the
  PCID no-flush bit) is clear. PCID is *not* assumed off: both roots may share
  PCID zero, and the switch is a flushing reload.
* G bit clear on user leaves is not assumed: it is derived from the checked
  tables (`Ready` carries `NoGlobalUser`, preserved by every fill).
* Only data loads at CPL3 and virtual addresses below `KBASE` are covered.
  No claim about speculative, paging-structure-cache-independent or
  microarchitectural channels, nor about instruction fetch or stores.

Reuse part (`XSt` model of `ServiceReuse`): every private byte of both
tenants is zero at retirement, and after restaging it equals a function of
the new request only, so no previous-tenant byte survives the remap. -/
namespace FormLang.Architecture.ServicePilotTlb
open X86 Sys.KBootPages BootCacheLive BootCacheWalk

theorem peer_peer (t : Tenant) : peer (peer t) = t := by cases t <;> rfl

/-- State reached by switching to the other tenant's root and running loads. -/
def afterSwitch (s : MSt) (rs : Nat) (ops : List (Nat × Nat)) : MSt :=
  loads ops (step (.movCr3 rs) s).1

theorem switch_ready {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat)) :
    Ready b (peer t) (afterSwitch s rs ops) :=
  (h.switch rs selected).loads ops

/-- Main result: after the switch, no translation (cached or walked) of any
user address below `KBASE` reaches a private frame of the previous tenant,
for every subsequent load sequence. -/
theorem no_stale_access {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    {va p : Nat} {wr : Bool} (low : va < KBASE)
    (success : (xlate (afterSwitch s rs ops) va wr).1 = some p) :
    ¬ privateByte t p := by
  have r := switch_ready h rs selected ops
  have := xlate_no_cross r.live r.psc r.tlb r.user low success
  rwa [peer_peer] at this

/-- Cache-level form: every user-accessible TLB entry visible under the
current PCID after the switch names only the shared read-only page or a
frame of the incoming tenant. Global user entries do not exist. -/
theorem cached_entries {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat)) :
    let r := afterSwitch s rs ops
    BootCache.NoGlobalUser r ∧
    ∀ v e, r.tlb (pcid r) v = some e → uBit e = true →
      (fr e = 0x200000 ∧ wBit e = false) ∨
      fr e = (root (peer t) + 4)*4096 ∨ fr e = (root (peer t) + 5)*4096 :=
  let r := switch_ready h rs selected ops
  ⟨r.tlb.globals, r.tlb.localFrame⟩

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse ServiceReuseChain in
/-- Frames are scrubbed before remap: at retirement every private word of
both tenants is zero, and after restaging lane `i` with request `q` every
private word equals `expected i q`, independent of all earlier contents. -/
theorem scrubbed_before_remap {b : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} (ok : ServiceCapstone.check b = some uart)
    (exit : Guest.Exit.check b) (p : Pair b B lsr) (post : Outcome p uart)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool) :
    Retired p.d.out ∧
    ∀ t a, privateByte t a → (reuse p.d.out i q).m.mem (cell a) = expected i q a :=
  ⟨⟨post.dead, cleared_word ok exit p⟩, word ok exit p small i⟩

end FormLang.Architecture.ServicePilotTlb
