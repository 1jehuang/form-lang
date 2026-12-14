import FormLang.Architecture.ServicePilotOnlyBRestore

/-! Tenant B frame slot 17 (saved RIP) from the pilot staging writes.

`ServicePilotOnlyB.ready_entry`/`ready_published` take the premise
`raw (frame true + 8*17) = 0x200002`. It is not an image byte. Here it is
traced to the staging code that writes it before B entry.

Staging facts (`buildB`, the B frame fixture of `ServicePilotTenantB`, and
`both`, which stages A then B):
* `slot17_buildB`/`slot17_both`: after staging, slot 17 is exactly `entry q`
  (A's later or earlier writes never touch it).
* `slot17_iff`: staged slot 17 = 0x200002 iff the request is a resume
  (`Resume q`: vector 32 with timer 0x200002, or vector 6 with fault 0x200002).
* `slot17_default`: for any other vector the staged slot is 0x200000, so the
  premise is *false* for ordinary requests. It is not a fact of every run.

Composition (all `ServicePilotOnly.check`, no Capstone):
* `ready_staged`: `ServicePilotOnlyB.ready_entry` over `buildB x q` with
  both frame premises discharged from staging: slot 18 = 0x23 always, slot 17
  = 0x200002 from `Resume q`. Plus `ServicePilotOnlyBRestore.ready`'s GPRs.
* `ready_staged_any`: for every request (no `Resume`), the same path is `Ready`
  with IRET RIP `entry q`. The 0x200002 value was never needed for `Ready`.
* `published_staged`: `ServicePilotOnlyB.ready_published` with f17/f18 discharged.

Run-derived alternative: `ServicePilotTenantBPublish.entry_frame` derives
slot 17 = 0x200002 from `ServiceLoaded.Result` (B's real yield via INT 0x80
at 0x200000), but needs `ServiceCapstone.check`, which
`ServicePilotOnly.capstone_excludes` shows is incompatible with
`ServicePilotOnly.check`. So composing that with the pilot-only results is
vacuous; `capstone_vacuous` records it.

Remaining premises: `LoadedX b x`, `q.count ≤ 256`, `Resume q` (for 0x200002),
and RAX = `token true` / publish premises as in `ServicePilotOnlyB`. -/
namespace FormLang.Architecture.ServicePilotSlot17
open Backend.X64 X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotFrame ServicePilotIretLink ServicePilotTableBridge ServicePilotGprRestore
  ServicePilotTenantB ServicePilotOnlyB ServicePilotOnlyBRestore
open BootPair (token)
open BootInterrupt (regs frame)

/-- Requests whose staged saved RIP is 0x200002 (resume after B's `INT 0x80`). -/
def Resume (q : Request) : Prop :=
  (q.vector = 32 ∧ q.timer = 0x200002) ∨ (q.vector ≠ 32 ∧ q.vector = 6 ∧ q.fault = 0x200002)

theorem entry_iff (q : Request) : entry q = 0x200002 ↔ Resume q := by
  unfold ServicePilotFrame.entry Resume
  by_cases h32 : q.vector = 32 <;> by_cases h6 : q.vector = 6 <;> simp [h32, h6] <;> omega

/-- The B staging writes `entry q` into slot 17. -/
theorem slot17_buildB (x : XSt) (q : Request) :
    (buildB x q).m.mem (frame true + 8*17) = entry q := by
  rw [buildB_slots x q 17 (by omega)]; rfl

theorem slot18_buildB (x : XSt) (q : Request) :
    (buildB x q).m.mem (frame true + 8*18) = 0x23 := by
  rw [buildB_slots x q 18 (by omega)]; rfl

/-- Staging both tenants: B's slot 17 is `entry qB`. -/
theorem slot17_both (x : XSt) (q qB : Request) :
    (both x q qB).m.mem (frame true + 8*17) = entry qB := slot17_buildB _ _

theorem slot17_iff (x : XSt) (q : Request) :
    (buildB x q).m.mem (frame true + 8*17) = 0x200002 ↔ Resume q := by
  rw [slot17_buildB]; exact entry_iff q

/-- For non-trap/non-timer requests the staged slot is 0x200000, not 0x200002. -/
theorem slot17_default (x : XSt) (q : Request) (h32 : q.vector ≠ 32) (h6 : q.vector ≠ 6) :
    (buildB x q).m.mem (frame true + 8*17) = 0x200000 ∧
      (buildB x q).m.mem (frame true + 8*17) ≠ 0x200002 := by
  rw [slot17_buildB]; simp [ServicePilotFrame.entry, h32, h6]

/-- `ServicePilotOnlyB.ready_entry` over the staged memory, frame premises discharged. -/
theorem ready_staged {b : ByteArray} (ok : ServicePilotOnly.check b = true) {x : XSt}
    (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) (res : Resume q)
    {rax : Nat} (sel : rax = token true) (r : Nat) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    ∃ s u, pathT b rax raw k = some (s, u) ∧ pathB b raw k = some (s, u) ∧
      restorePathB b raw k = some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) ∧
      restoreXB b raw k = restorePathB b raw k ∧ restoreLB b raw r k = restorePathB b raw k ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 ∧
      (∀ g ∈ regs, popAt raw (frame true) regs.reverse 0 s.reg g = argB q g) := by
  intro raw k w
  obtain ⟨s, u, h1, h2, h3, h4, h5, rd, c, lv, m, hu, a, d⟩ :=
    ServicePilotOnlyB.ready_entry ok (loaded_buildB l q small) sel
      ((slot17_iff x q).2 res) (by rw [slot18_buildB]) r
  exact ⟨s, u, h1, h2, h3, h4, h5, rd, c, lv, m, hu, a, d,
    poppedB raw q (fun i hi => buildB_slots x q i hi) s.reg⟩

/-- Every request: B is `Ready` on the staged memory with IRET RIP `entry q`. -/
theorem ready_staged_any {b : ByteArray} (ok : ServicePilotOnly.check b = true) {x : XSt}
    (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, restorePathB b raw k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ u.1 = entry q ∧ (u.1 = 0x200002 ↔ Resume q) ∧
      (∀ g ∈ regs, s.reg g = argB q g) := by
  intro raw k
  obtain ⟨s, u, h1, -, -, rd, c, lv, -, hu, -, g, -⟩ := ServicePilotOnlyBRestore.ready ok l q small r
  have e : u.1 = entry q := by rw [hu]
  exact ⟨s, u, h1, rd, c, lv, e, e ▸ entry_iff q, g⟩

/-- `ServicePilotOnlyB.ready_published` over the staged memory, frame premises discharged. -/
theorem published_staged {b : ByteArray} (ok : ServicePilotOnly.check b = true) {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*BootPair.result) false)
    (held : z.m.mem (8*BootPair.result) = token true)
    {x : XSt} (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) (res : Resume q) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = ServicePilotPublishB.pilotSite.resumePC ∧
    ∃ s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k = some (s, u) ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 :=
  ServicePilotOnlyB.ready_published ok hit held (loaded_buildB l q small)
    ((slot17_iff x q).2 res) (by rw [slot18_buildB])

/-- The run-derived slot 17 (`ServicePilotTenantBPublish.entry_frame`) lives under
`ServiceCapstone.check`, which excludes the pilot-only check. -/
theorem capstone_vacuous {b : ServiceCertificate.Image} {u : Receipt.Bytes}
    (h : ServiceCapstone.check b = some u) : ServicePilotOnly.check b = false :=
  ServicePilotOnly.capstone_excludes h

end FormLang.Architecture.ServicePilotSlot17
