import FormLang.Architecture.ServicePilotTableRun
import FormLang.Architecture.ServicePilotEnter

/-! Deriving the `Ready` premise of `ServicePilotTableRun.load_word/load_byte`
from the pilot's own data instead of supplying it.

Model boundary. `X86.Insn` (the `MSt` model of `BootCacheWalk`) has
`movCr3` but no `IRET`, no privilege transition and no supervisor-mode
instruction stream. The `XSt`/`St` models of `ServicePilotEnter`/`ServicePilotFrame`
have the IRET frame (`iret`: CS `0x23`, RFLAGS `0x202`, RSP `0x205000`,
SS `0x1b`) and the restore, but no CR3, TLB or PSC. So the link is:

* `supervisor b raw t`: the supervisor `MSt` before the CR3 load, its
  table words read from the pilot's raw memory `raw` (`tableWordView`), source
  register 0 holding `jobCR3 b t`, all caches arbitrary except
  `NoGlobalUser` (cold here).
* `entered k rs`: one modeled `movCr3 rs` step, followed by the *unmodeled*
  IRET, represented only by setting `cpl := 3` (all other fields unchanged,
  which matches IRET not touching CR3/TLB/PSC/memory).
* `entered_ready`: `Ready b t (entered k rs)` from the image certificate,
  table agreement of `k.mem`, `NoGlobalUser k`, and the selected register.
  No assumption about any previous TLB/PSC contents of the current PCID.
* `certified`, `pilot_ready`: for the loaded pilot (`ServiceLoaded.Result`), the entered
  state built from `p.d.out.m.mem` is `Ready b t` with only the image check.
* `load_word`/`load_byte`: `ServicePilotTableRun` versions with `h` discharged.

Exact missing step: an `MSt`-level semantics of the supervisor path from
`ServicePilotEnter.staged_restore` to IRET (the `MOV CR3` site in the
supervisor code and the `IRET` instruction as a CPL0 to CPL3 transition) and
a refinement relating `XSt` memory to `MSt.mem`. The CR3 source value is
taken as a premise-free construction (`supervisor`), not read from the
pilot's checked code bytes. -/
namespace FormLang.Architecture.ServicePilotReadyDerive
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb

/-- Supervisor CR3 load then the (unmodeled) IRET privilege drop. -/
def entered (k : MSt) (rs : Nat) : MSt := { (step (.movCr3 rs) k).1 with cpl := 3 }

theorem entered_ready {b : ByteArray} {t : Tenant} {k : MSt} {rs : Nat}
    (cert : accept b = true) (tables : Tables b k.mem) (g : BootCache.NoGlobalUser k)
    (selected : k.reg rs = jobCR3 b t) : Ready b t (entered k rs) := by
  have c := cert
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  have job := c.2 t (by cases t <;> simp)
  have value : k.reg rs = root t * 4096 := selected.trans job
  have bound : k.reg rs < 2^63 := by rw [value]; cases t <;> decide
  have nf : k.reg rs / 2^63 % 2 ≠ 1 := by rw [Nat.div_eq_of_lt bound]; decide
  have safe := BootCache.flush g t rs nf
  refine ⟨?_, ?_, ⟨safe.globals, safe.localFrame⟩, rfl⟩
  · apply live_of_job (s := entered k rs) cert tables
    change k.reg rs % 2^63 = jobCR3 b t
    rw [Nat.mod_eq_of_lt bound, selected]
  · apply pscSound_cold
    intro kk key
    have clear := movCr3_psc rs k kk key
    change (step (.movCr3 rs) k).1.psc (k.reg rs % 2^63 % 4096) kk key = none
    simpa only [ite_eq_right nf] using clear

/-- Supervisor state just before the CR3 load, from pilot raw memory. -/
def supervisor (b : ByteArray) (raw : Nat → Nat) (t : Tenant) : MSt where
  reg := fun _ => jobCR3 b t
  mem := tableWordView raw
  cr3 := 0
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0

/-- The CPL3 state entered by the pilot for tenant `t`. -/
def pilotEntered (b : ByteArray) (raw : Nat → Nat) (t : Tenant) : MSt :=
  entered (supervisor b raw t) 0

theorem entered_cr3 {b : ByteArray} (cert : accept b = true) (raw : Nat → Nat) (t : Tenant) :
    (pilotEntered b raw t).cr3 = jobCR3 b t ∧ (pilotEntered b raw t).cpl = 3 := by
  have c := cert
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  have job := c.2 t (by cases t <;> simp)
  have bound : jobCR3 b t < 2^63 := by rw [job]; cases t <;> decide
  exact ⟨Nat.mod_eq_of_lt bound, rfl⟩

theorem supervisor_ready {b : ByteArray} {raw : Nat → Nat} (cert : accept b = true)
    (bytes : ServicePilotTableBridge.ByteTables b raw) (t : Tenant) :
    Ready b t (pilotEntered b raw t) :=
  entered_ready cert (fun u l hl i hi => by
      show X86.Ni.Same (tableWordView raw _) _
      rw [tableWordView_interprets raw u l hl i hi]
      exact bytes u l hl i hi)
    (fun _ _ h => nomatch h) rfl

section Pilot
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open ServicePilotTlbReuse ServicePilotTableBridge

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- The image check yields the table-root certificate used by `Ready`. -/
theorem certified (ok : ServiceCapstone.check b = some uart) : Sys.KBootPages.accept b = true := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  simp only [PairedImage.accept, Bool.and_eq_true] at cert
  exact cert.1.1

/-- The CPL3 state entered for tenant `t` over the loaded pilot's retired
memory satisfies `Ready b t`, from the image check and the run only. -/
theorem pilot_ready (ok : ServiceCapstone.check b = some uart)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (t : Tenant) : Ready b t (pilotEntered b p.d.out.m.mem t) :=
  supervisor_ready (certified ok) (ServicePilotTableRun.loaded_tables ok run) t

/-- `ServicePilotTableRun.load_word` with the `Ready` premise derived. -/
theorem load_word (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool) (t : Tenant)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge (pilotEntered b p.d.out.m.mem t) (reuse p.d.out i q).m.mem t
      (fun a => (reuse p.d.out i q).m.mem (cell a))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q pa)) :=
  ServicePilotTableRun.load_word ok exit run small i (pilot_ready ok run t) rs ops rd ra

/-- `ServicePilotTableRun.load_byte` with the `Ready` premise derived. -/
theorem load_byte (ok : ServiceCapstone.check b = some uart)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool) (t : Tenant)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge (pilotEntered b p.d.out.m.mem t) (reuse p.d.out i q).m.mem t
      (Scrub.Low.byte (reuse p.d.out i q))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
        Isa.getB (ServiceReuse.expected i q pa) (pa%8) 1)) :=
  ServicePilotTableRun.load_byte ok run small i (pilot_ready ok run t) rs ops rd ra

end Pilot

end FormLang.Architecture.ServicePilotReadyDerive
