import FormLang.Architecture.ServicePilotPublishB

/-! The pilot/paired conflict at the dispatch call site 0x100310..0x100337,
characterized exactly, and the bridge used by the run-level publish theorems.

Conflict (`diff_exact`, `site_diff`): the 39 pilot bytes `pilotCall` and the
paired certificate bytes `PairedImage.callBytes` agree at every index except the
three low displacement bytes

* 18 (low byte of `CALL rel32` 18..21): 0x4a vs 0x1a, form_dispatch
  0x100670 (pilot) vs 0x100640 (paired),
* 35, 36 (low bytes of `JZ rel32` 35..38): f2 02 vs 0d 0d, done 0x100629
  (pilot) vs 0x101044 (paired).

Decoded, the sites differ only in `callee` and `donePC`. Since
`PairedImage.accept` pins exactly `callBytes` at 0x1310 (and the paired
dispatcher at 0x1640), no image satisfies both (`paired_excludes`). A
"pilot-specific paired acceptance" that keeps the rest of `PairedImage.accept`
would still have to replace the 0x1640 dispatcher pin and all downstream
run lemmas (`ServiceLoaded`) are stated over `PairedImage`/`ServiceCapstone`,
so it is not provided here.

Bridge (`agree`, `pilot_semantics`): the run uses the site only through
`reload` (depends on `reload`) and `nextPC` on a nonzero published value
(depends on `reload`, `resumePC`). Both fields are fixed identically by the
pilot check, so for every image `b'` with the pilot check, the site decoded
from `b'` has the same reload state as `service` on every state, and the same
next PC on every state whose reloaded value is nonzero.

`run_publish_pilot` and `ready_published_pilot` restate
`ServicePilotPublishB.run_publish`/`ready_published` with the publish site
taken as *the site decoded from any pilot-checked image* `b'`. The run itself
still comes from the paired image `b` (`ServiceCapstone.check b`); `b ≠ b'`
necessarily (`images_distinct`). A run-level statement from the pilot check
alone (one image) is not derivable without a pilot-image run model.
`run_publish_check` gives the pilot-check-alone publish facts for any state
with a translated `next` holding `token true`. -/
namespace FormLang.Architecture.ServicePilotPairedSite
open Backend.X64 Backend.X64.Dispatch BootPair BootCallSite X86 ServicePilotTenantB
  ServicePilotPublishB

/-- The differing displacement bytes of CALL and JZ in the 39-byte site. -/
def rel32 (i : Nat) : Bool := i == 18 || i == 35 || i == 36

/-- The two byte strings agree exactly off the rel32 displacements and differ
at each of those three bytes. -/
theorem diff_exact : pilotCall.size = 39 ∧ PairedImage.callBytes.size = 39 ∧
    ∀ i : Fin 39, (pilotCall.data[i]! = PairedImage.callBytes.data[i]!) ↔ rel32 i = false := by
  decide +kernel

theorem site_diff : BootCallSite.decode PairedImage.callBytes = some service ∧
    BootCallSite.decode pilotCall = some pilotSite ∧
    pilotSite = { service with callee := 0x100670, donePC := 0x100629 } ∧
    service.callee = 0x100640 ∧ service.donePC = 0x101044 := by
  decide +kernel

theorem images_distinct {b b' : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotPublishB.check b') : b ≠ b' := by
  rintro rfl; exact paired_excludes cert ok

/-- Sites sharing reload address and resume target have identical reload
semantics and identical next PC whenever the reloaded RAX is nonzero. -/
theorem agree {c c' : Site} (hr : c.reload = c'.reload) (hp : c.resumePC = c'.resumePC)
    (z : XSt) : reload c z = reload c' z ∧
      ((reload c z).zf = false → nextPC c z = nextPC c' z) := by
  have e : reload c z = reload c' z := by unfold reload; rw [hr]
  refine ⟨e, fun h => ?_⟩
  unfold nextPC; rw [← e, h]; simp [hp]

/-- What the pilot check alone establishes about the run's site semantics. -/
theorem pilot_semantics {b' : ByteArray} (ok : ServicePilotPublishB.check b') :
    ∃ c, BootCallSite.decode (b'.extract 0x1310 0x1337) = some c ∧
      c.reload = service.reload ∧ c.resumePC = service.resumePC ∧
      ∀ z, reload c z = reload service z ∧
        ((reload c z).zf = false → nextPC c z = nextPC service z) :=
  ⟨pilotSite, decoded ok, rfl, rfl, agree rfl rfl⟩

/-- Publish facts from the pilot check alone, on any state whose `next` is
translated and holds `token true`. -/
theorem run_publish_check {b' : ByteArray} (ok : ServicePilotPublishB.check b') {z : XSt}
    (k : MSt) (hit : Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    ∃ c, BootCallSite.decode (b'.extract 0x1310 0x1337) = some c ∧
      (reload c z).r 0 = token true ∧ nextPC c z = 0x100337 := by
  obtain ⟨d, r, n, -⟩ := publish_path ok hit held (fun _ => 0) k
  exact ⟨pilotSite, d, r, n⟩

open Guest ServiceRun ServiceCertificate

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- `run_publish` with the site decoded from any pilot-checked image. -/
theorem run_publish_pilot (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    {b' : ByteArray} (pilot : ServicePilotPublishB.check b')
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire) :
    ∃ c, BootCallSite.decode (b'.extract 0x1310 0x1337) = some c ∧
      (reload c p.a.z).r 0 = token true ∧ nextPC c p.a.z = 0x100337 :=
  ⟨pilotSite, decoded pilot, run_publish ok exit run⟩

/-- `ready_published` with the site decoded from any pilot-checked image. -/
theorem ready_published_pilot (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (enter : ServicePilotEnter.check b) {b' : ByteArray} (pilot : ServicePilotPublishB.check b')
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire) (r : Nat) :
    let raw := p.a.out.m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    ∃ c, BootCallSite.decode (b'.extract 0x1310 0x1337) = some c ∧
      nextPC c p.a.z = c.resumePC ∧
      ∃ s u, pathT b ((reload c p.a.z).r 0) raw k = some (s, u) ∧
        BootCacheWalk.Ready b .b s ∧ s.cr3 = Sys.KBootPages.jobCR3 b .b ∧ s.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 :=
  by intro raw k w; exact ⟨pilotSite, decoded pilot, ready_published ok exit enter run r⟩

end FormLang.Architecture.ServicePilotPairedSite
