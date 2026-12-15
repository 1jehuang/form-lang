import FormLang.Stage2.NativeTrapRunImage
import FormLang.Stage2.NativeDevice

/-! Cold payload execution through the actual M-mode report. As in the boot
and physical payload models, assume the specified reset, usable PMP/Sv39,
coherent instruction reads, uninterrupted retirement and ordinary sequential
RAM accesses without hardware faults or other writers. A delivery returning
`none` denotes interruption, delegation, or other loss of that execution
window. A successful delivery is *not* an assumption about code, the report,
a counter delta or a shutdown. Only the local trap interface is constrained.
The monitor's trace is established separately from device acceptance. -/
namespace FormLang.Stage2.NativeTrapRun
open Backend.Rv64 NativeBootstrap NativePhysical NativeBootStub NativeDevice

/-- M-mode arrival. Do not carry the payload's GP-relative word shadow across
this boundary. `csr` denotes the samples read at entry, not a frozen timer. -/
structure Entry where
  vector : Nat
  csr : Nat → Nat
  regs : Nat → Nat
  ram : Bytes

def Entry.cpu (a : Entry) : RSt := ⟨a.regs, view a.ram⟩

abbrev Delivery := State → Nat → Nat → (Nat → Nat) → Bytes → Option Entry

/-- Local requirements of the S-mode ECALL interface (privileged ISA v1.12),
with `minstret` enabled. The ECALL is not retired. Do not constrain unused
CSRs, other instructions, or other trap causes. -/
structure Trap (t : State) (pc n : Nat) (regs : Nat → Nat) (b : Bytes) (a : Entry) : Prop where
  destination : a.vector = t.csr CSR_MTVEC
  cause : a.csr CSR_MCAUSE = 9
  epc : a.csr CSR_MEPC = t.pc + 4*pc
  sample : a.csr CSR_MINSTRET = (t.retired + n) % W
  scratch : a.csr CSR_MSCRATCH = t.csr CSR_MSCRATCH
  registers : a.regs = regs
  memory : a.ram = b

theorem Trap.bridge {t pc n b a} {v : RSt} (h : Trap t pc n v.x b a) :
    a.cpu = enter v b := by rw [Entry.cpu, h.registers, h.memory]; rfl

/-- Quantify only over initialized S-mode entries and in-image, aligned
ECALL sites. A competing writer or nested trap is outside this window. -/
def Uninterrupted (route : Delivery) : Prop :=
  ∀ {text} t pc n regs b, NativeBootStub.Ready (cold text) t → t.pc + 4*pc + 4 ≤ DIGITS →
    readLE b (t.pc + 4*pc) 4 = ecall →
    ∃ a, route t pc n regs b = some a ∧ Trap t pc n regs b a

structure World where
  route : Delivery
  device : Controller

structure Reliable (world : World) : Prop where
  window : Uninterrupted world.route
  devices : Responsive world.device

/-- An explicit witness using the same CSR convention as ApplicationBoot. -/
def direct : Delivery := fun t pc n regs b =>
  some ⟨t.csr CSR_MTVEC, applicationTrapCSR t pc n, regs, b⟩

theorem direct_ok : Uninterrupted direct := by
  intro text t pc n regs b _ _ _
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reliable : Reliable ⟨direct, ready⟩ := ⟨direct_ok, responsive⟩

/-- Executed boot and actual route. In particular MEPC names an ECALL in the
very same RAM passed to the monitor, with no address wrap or scratch overlap. -/
structure Arrival (route : Delivery) (text : List Nat) (counter pc n : Nat) (v : RSt)
    (b : Bytes) (t : State) (a : Entry) : Prop where
  start : run (boot (RAM + 0x800)) (reset (cold text) counter) = some t
  ready : NativeBootStub.Ready (cold text) t
  retired : t.retired = counter + 60
  issued : route t pc n v.x b = some a
  trap : Trap t pc n v.x b a
  vector : a.vector = RAM + 0x800
  site : a.csr CSR_MEPC = PAYLOAD + 4*pc
  aligned : a.csr CSR_MEPC % 4 = 0
  below : a.csr CSR_MEPC + 4 ≤ DIGITS
  instruction : readLE b (a.csr CSR_MEPC) 4 = ecall

/-- A cold physical trace, independent of device response. `m` is the input
RAM before placement, `b` the bytes at ECALL, `final` the bytes after SW.
The scratch is completely arbitrary initially. All monitor data accesses use
the byte view, including the seven-instruction prefix. -/
structure Trace (route : Delivery) (file : Artifact.Bytes) (text : List Nat) (m : Bytes)
    (counter pc n : Nat) (v : RSt) (b final : Bytes) : Prop where
  fits : Fits file
  bootRead : bootWords file = some (boot (RAM + 0x800))
  handlerRead : handlerWords file = some handler
  tablesRead : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0])
  payload : RamHalt file (initialTarget text) (place file m) (pc : Int) v b n
  resident : Resident file b
  scratch : ∀ i < 32, b (DIGITS+i) = m (DIGITS+i)
  execution : ∃ t a u last, Arrival route text counter pc n v b t a ∧
    NativeMonitor.Steps handler a.csr 0 a.cpu 142 u 7 ∧ u.mem = view b ∧
    u.rd 11 = UART_PA ∧ u.rd 9 = 9 ∧ u.rd 10 = 9 ∧ u.rd 8 = (n + 4) % W ∧
    NativeReport.Run 142 u 199 last (NativeReport.output ((n + 4) % W)) ∧ last.mem = view final
  frame : Frame b final

structure Live (world : World) (file : Artifact.Bytes) (text : List Nat) (m : Bytes)
    (counter pc n : Nat) (v : RSt) (b final : Bytes) : Prop
    extends Trace world.route file text m counter pc n v b final where
  reported : Reported world.device ((n + 4) % W)

theorem Trace.final_image {route file text m counter pc n v b final}
    (h : Trace route file text m counter pc n v b final) : Resident file final :=
  h.resident.report h.fits h.frame

theorem Trace.live {world : World} {file text m counter pc n v b final}
    (h : Trace world.route file text m counter pc n v b final) (response : Responsive world.device) :
    Live world file text m counter pc n v b final := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, report, _⟩ := h.execution
  exact ⟨h, NativeDevice.reported response report⟩

/-- Refusing the trap prevents even this trace, independently of devices. -/
theorem interrupted {file text m counter pc n v b final} :
    ¬ Trace (fun _ _ _ _ _ => none) file text m counter pc n v b final := by
  intro h
  obtain ⟨_, _, _, _, entry, _⟩ := h.execution
  cases entry.issued

/-- The same physical execution could instead run indefinitely at the
resident spin word if only the UART were responsive. -/
theorem Trace.unresponsive {route file text m counter pc n v b final}
    (h : Trace route file text m counter pc n v b final) :
    let obs := consume uartOnly [] (NativeReport.output ((n + 4) % W))
    obs.serial.map UInt8.toNat = line ((n + 4) % W) ∧ obs.shutdown = false ∧
    readLE final (RAM + 0x800 + 4*199) 4 = jal 0 0 ∧
    ∃ last, last.mem = view final ∧ ∀ csr k, NativeMonitor.Steps handler csr 199 last 199 last k := by
  obtain ⟨_, _, _, last, _, _, _, _, _, _, _, report, bytes⟩ := h.execution
  obtain ⟨chars, on, spin⟩ := NativeDevice.unresponsive report
  exact ⟨chars, on, h.final_image.handler_word h.handlerRead spin_word, last, bytes, spin⟩

/-- Read the retired count structurally instead of reducing the 60-step
fold on symbolic input registers. Only a successful step contributes. -/
private theorem retired_step {w s t} (ok : step w s = some t) : t.retired = s.retired + 1 := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ok
  obtain ⟨_, _, h⟩ := ok
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  · split at h
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq; rfl
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> cases h <;> rfl

private theorem retired_fold {s t : State} {words : List Nat}
    (ok : words.foldlM (fun u w => step w u) s = some t) :
    t.retired = s.retired + words.length := by
  induction words generalizing s with
  | nil => cases ok; rfl
  | cons w ws ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, first, rest⟩ := ok
    rw [ih rest, retired_step first, List.length_cons]; omega

private theorem boot_count {text counter t}
    (start : run (boot (RAM + 0x800)) (reset (cold text) counter) = some t) :
    t.retired = counter + 60 := by
  obtain ⟨_, steps, rfl⟩ := Option.map_eq_some_iff.mp start
  exact retired_fold steps

private theorem delta {route text counter pc n v b t a}
    (arr : Arrival route text counter pc n v b t a) :
    wr ((a.csr CSR_MINSTRET : Int) - a.csr CSR_MSCRATCH) = (n + 4) % W := by
  rw [arr.trap.sample, arr.trap.scratch, arr.ready.sample, arr.retired, wr,
    Int.natCast_emod, Int.natCast_emod, Int.cast_ofNat_Int, ← Int.sub_emod,
    show (↑(counter + 60 + n) : Int) - ↑(counter + 60 - 4) = ↑(n + 4) by omega]
  rfl

end FormLang.Stage2.NativeTrapRun

namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativeTrapRun NativePhysical

/-- Use the boot and layout part of the earlier word execution, *not* its
word-memory report witness. Both fresh executions below start from the
physical halt: the dispatched registers are those of `v` and every scratch
byte comes from `b`. No device assumptions are needed to issue the stores. -/
theorem ApplicationBoot.trace {file text counter pc n v m b route}
    (booted : ApplicationBoot file text counter pc n v) (fit : Fits file)
    (halt : RamHalt file (initialTarget text) (place file m) (pc : Int) v b n)
    (window : Uninterrupted route) : ∃ final, Trace route file text m counter pc n v b final := by
  obtain ⟨_, _, t, _, _, _, bootRead, handlerRead, tablesRead, _, start, ready, _⟩ := booted
  obtain ⟨P, dec, path, stop⟩ := halt
  have image := (placed file m).payload fit path
  obtain ⟨below, instruction⟩ := image.payload_word fit dec stop
  change PAYLOAD + 4*pc + 4 ≤ DIGITS at below
  change readLE b (PAYLOAD + 4*pc) 4 = ecall at instruction
  obtain ⟨a, issued, trap⟩ := window t pc n v.x b ready
    (by rw [ready.pc]; exact below) (by rw [ready.pc]; exact instruction)
  have site := trap.epc.trans (congrArg (· + 4*pc) ready.pc)
  have arr : Arrival route text counter pc n v b t a :=
    ⟨start, ready, boot_count start, issued, trap, trap.destination.trans ready.vector, site,
      by rw [site]; unfold PAYLOAD RAM; omega, by rw [site]; exact below, by rw [site]; exact instruction⟩
  obtain ⟨u, dispatch, sample, uart, cause, nine, preserved⟩ :=
    NativeMonitor.handler_dispatch a.csr a.cpu
  have memory : u.mem = view b := by rw [preserved, trap.bridge (v := v)]; rfl
  have count : u.rd 8 = (n + 4) % W := sample.trans (delta arr)
  have mcause : a.csr 0x342 = 9 := trap.cause
  rw [ite_eq_left mcause] at dispatch
  obtain ⟨last, report⟩ := NativeReport.success u uart (by rw [count]; exact Nat.mod_lt _ (by decide))
  rw [count] at report
  obtain ⟨final, bytes, frame⟩ := report_frame (b := b) report memory
  refine ⟨final, fit, bootRead, handlerRead, tablesRead, ⟨P, dec, path, stop⟩, image, ?_,
    ⟨t, a, u, last, arr, dispatch, memory, uart, cause.trans mcause, nine, count, report, bytes⟩, frame⟩
  intro i hi
  have : DIGITS + 32 ≤ DATA_PA := by decide
  exact (path.frame (.inl (by omega))).trans (place_outside fit (.inr (Nat.le_add_right ..)))

theorem ApplicationBoot.live {file text counter pc n v m b world}
    (booted : ApplicationBoot file text counter pc n v) (fit : Fits file)
    (halt : RamHalt file (initialTarget text) (place file m) (pc : Int) v b n)
    (ok : Reliable world) : ∃ final, Live world file text m counter pc n v b final := by
  obtain ⟨final, trace⟩ := booted.trace fit halt ok.window
  exact ⟨final, trace.live ok.devices⟩

end FormLang.Stage2.NativeBootstrap

namespace FormLang.Stage2.NativeTrapRun
open Backend.Rv64 NativeBootstrap NativePhysical NativeDevice

/-- An unconditional counterexample on a real image: the empty payload's
first instruction is ECALL. Both controllers see the same physical run. Even
if the boot sample wraps, both transmit `4` and only the first powers off. -/
theorem ignored_shutdown (counter : Nat) :
    let file := (compilerImage [.ecall]).data.toList
    let m := snapshot (Artifact.framed [])
    let obs := consume uartOnly [] (NativeReport.output 4)
    ∃ final, Trace direct file [] m counter 0 0 (initialTarget []) (place file m) final ∧
      Reported ready 4 ∧ obs.serial.map UInt8.toNat = line 4 ∧ obs.shutdown = false ∧
      readLE final (RAM + 0x800 + 4*199) 4 = jal 0 0 ∧
      ∃ last, last.mem = view final ∧ ∀ csr k, NativeMonitor.Steps handler csr 199 last 199 last k := by
  intro file m obs
  have ok : lowerA [] = .ok [.ecall] := rfl
  have size : [RInstr.ecall].length * 4 ≤ 0xec000 := by decide
  have dec := decode_image ok size
  have halt : RamHalt file (initialTarget []) (place file m) 0 (initialTarget []) (place file m) 0 :=
    ⟨_, dec, .refl, rfl⟩
  have start := application_boot (text := []) (pc := 0) size .refl rfl dec counter
  obtain ⟨final, live⟩ := start.live (image_fits size) halt reliable
  exact ⟨final, live.toTrace, live.reported, live.toTrace.unresponsive⟩

end FormLang.Stage2.NativeTrapRun
