import FormLang.Architecture.BootPortSetup
import FormLang.Architecture.ServicePlatformCall

/-! Staged entry, programming and yield projections, using the same decoder
input read back from PT_LOAD RAM. This does not join the projections by a
continuous machine run. The startup callee has its own execution proof. -/
namespace FormLang.Architecture.ServicePlatformSetup
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePlatform ServicePlatformSnapshot BootByteWalk

variable {initial ram : Bytes}

/-- The register landing, TSS and IDT setup, port sequence and first call are
about one image. In the gate observation, the incoming RSP0 comes from the
selected job's TSS write, independent of the previous bytes. -/
structure Setup (t : ServiceModeSwitch.Output) (m : ByteArray) : Prop where
  paired : PairedImage.accept m = true
  landing : ServicePlatformLanding.run (m.extract 0x1049 0x1058) t.ip =
    some ⟨16,16,16,BootInterrupt.frame false,0x100058⟩
  task : BootTSS.task m = some 0x1010c0
  gate : ∀ g sw, BootIDT.lookup m (BootGate.vector g) sw =
    if sw && !BootIDT.userInt g then none else some (BootGate.base + BootGate.offset g)
  ports : ∀ al ah dx, BootPortSetup.run (m.extract 0x10c9 0x1116).data.toList al ah dx =
    some (BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic)
  call : ServicePlatformLanding.decodeCall (m.extract 0x1116 0x111b) 0x100116 =
    some (0x10040d,0x10011b)
  launch : BootTSS.launch m = some (BootTSS.planned staged false)
  resume : ∀ i, BootTSS.resumeAt m (BootPair.token i) = some (BootTSS.planned staged i)
  invoke : ∀ g sw s i bytes u gf,
    BootIDT.invoke m (BootGate.vector g) sw s i
      (BootTSS.fromBytes (BootTSS.writeStack bytes 0x1010c0 (BootTSS.planned staged i))
        0x1010c0 u) gf =
    BootIDT.invoke staged (BootGate.vector g) sw s i
      (BootTSS.setStack (BootTSS.planned staged i) u) gf

theorem setup (h : Handoff initial ram) {t : ServiceModeSwitch.Output}
    (e : ServiceModeSwitch.Effects t) (pad : Bytes) : Setup t (image ram pad) := by
  obtain ⟨ok,roots⟩ := admitted h pad
  have ports : BootPortSetup.check (image ram pad) := by
    apply BootPortSetup.exact_bytes.mpr
    rw [window h pad 0x10c9 0x1116 (by decide) (by decide), stagedView.extract]
    decide +kernel
  refine ⟨ok, ServicePlatformLanding.landing e (window h pad _ _ (by decide) (by decide)),
    BootTSS.installed ok, BootIDT.selected ok, BootPortSetup.trace ports,
    ServicePlatformLanding.call (window h pad _ _ (by decide) (by decide)),
    ServicePlatformGate.launch ok roots, ServicePlatformGate.resume ok roots, ?_⟩
  intro g sw s i bytes u gf
  rw [BootTSS.planned_readback]
  exact ServicePlatformGate.invoke ok staged_paired g sw s i _ gf

private theorem shim {m b : ByteArray}
    (eq : m.extract 0x19000 0x19050 = b.extract 0x19000 0x19050) :
    Guest.Shim.region m = Guest.Shim.region b :=
  by rw [Guest.Shim.region, Guest.Shim.region, eq]

/-- Keep the very same pair, memory predecessors, hooks and flags. All four
restore decodes, both yield gates and the second shim now use read-back bytes. -/
theorem entries (h : Handoff initial ram) {B : Nat} {lsr : Nat → Nat}
    {p : ServiceRun.Pair staged B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} {start : XSt}
    (old : ServiceLoaderTrace.Entries p ram scratch gf retire staged start)
    (pad : Bytes) : ServiceLoaderTrace.Entries p ram scratch gf retire (image ram pad) start := by
  obtain ⟨ok,roots⟩ := admitted h pad
  exact ServiceLoaderTrace.recode ok staged_paired roots
    (shim (window h pad 0x19000 0x19050 (by decide) (by decide))) old

#print axioms setup
#print axioms entries
end FormLang.Architecture.ServicePlatformSetup
