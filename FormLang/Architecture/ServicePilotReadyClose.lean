import FormLang.Architecture.ServicePilotRecordLink
import FormLang.Architecture.ServicePilotReadyDerive

/-! Closing `ServicePilotRecordLink.loaded_path_ready` on the actual supervisor state.

`k` is instantiated with `ServicePilotReadyDerive.supervisor b raw .a` where
`raw` is the pilot frame memory `(build p.d.out q).m.mem`. Its `Tables`
premise follows from `ByteTables` of that memory (`loaded_tables` transported
through `build_tables`), and `NoGlobalUser` holds because its TLB is empty.
`ready` then has only `ok` (`cert` derived as `paired`), `enter`, `run`, `q.count ≤ 256`, and
`ready_load_word`/`ready_load_byte` feed the resulting `Ready b .a s` into
`ServicePilotTableRun.load_word/load_byte`.

Gap: the GPR restore of `PairedImage.restoreBytes` is not modeled into
`MSt.reg`. `supervisor` sets every register to `jobCR3 b .a`. -/
namespace FormLang.Architecture.ServicePilotReadyClose
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- The supervisor state over a raw memory with byte tables has `Tables`. -/
theorem supervisor_tables {raw : Nat → Nat} (bytes : ByteTables b raw) (t : Tenant) :
    Tables b (ServicePilotReadyDerive.supervisor b raw t).mem :=
  fun u l hl i hi => by
    show X86.Ni.Same (tableWordView raw _) _
    rw [tableWordView_interprets raw u l hl i hi]
    exact bytes u l hl i hi

theorem supervisor_noGlobal (raw : Nat → Nat) (t : Tenant) :
    BootCache.NoGlobalUser (ServicePilotReadyDerive.supervisor b raw t) :=
  fun _ _ h => nomatch h

/-- The paired image certificate follows from the image check. -/
theorem paired (ok : ServiceCapstone.check b = some uart) : PairedImage.accept b = true :=
  (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1

/-- The loaded pilot frame memory has byte tables. -/
theorem frame_tables (ok : ServiceCapstone.check b = some uart)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) : ByteTables b (build p.d.out q).m.mem :=
  ServicePilotRecordLink.build_tables _ q small (ServicePilotTableRun.loaded_tables ok run)

/-- `loaded_path_ready` on the actual supervisor state: no `tables`/`g` premises. -/
theorem ready (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s u, supervisorPath b (build p.d.out q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem :=
  ServicePilotRecordLink.loaded_path_ready ok (paired ok) enter run q small _
    (supervisor_tables (frame_tables ok run q small) .a) (supervisor_noGlobal _ .a)

/-- End to end word load: the state reached by the supervisor path is the
`Ready` state of `ServicePilotTableRun.load_word`. -/
theorem ready_load_word (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, supervisorPath b (build p.d.out q).m.mem
        (ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a) = some (s, u) ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .a
        (fun a => (reuse p.d.out i q').m.mem (cell a))
      r.reg rs = jobCR3 b (peer .a) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .a pa ∧
      (Shared pa ∨ (privateByte (peer .a) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q' pa)) := by
  obtain ⟨s, u, h, r, c, l, -⟩ := ready ok enter run q small
  exact ⟨s, u, h, c, l, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_word ok exit run small' i r rs ops rd ra⟩

/-- End to end byte load, as `ready_load_word`. -/
theorem ready_load_byte (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, supervisorPath b (build p.d.out q).m.mem
        (ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a) = some (s, u) ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .a (Scrub.Low.byte (reuse p.d.out i q'))
      r.reg rs = jobCR3 b (peer .a) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .a pa ∧
      (Shared pa ∨ (privateByte (peer .a) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
          Isa.getB (ServiceReuse.expected i q' pa) (pa%8) 1)) := by
  obtain ⟨s, u, h, r, c, l, -⟩ := ready ok enter run q small
  exact ⟨s, u, h, c, l, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_byte ok run small' i r rs ops rd ra⟩

end FormLang.Architecture.ServicePilotReadyClose

