import FormLang.Stage2.NativeTrapRunBoot
import FormLang.Stage2.NativeDelivery

/-! Read the compiler's two artifacts only *after* its monitor has finished,
then execute the installed scalar ELF with a fresh data RAM, counter and
hardware world. The compiler's address safety is proved by `CompilerRun`.
An arbitrary consumer still needs scalar safety and UART exclusion. The host
read, sibling publication and descriptor model is that of `NativeDelivery`.
The physical machine, real filesystem and transport are not asserted to
implement their respective contracts. -/
namespace FormLang.Stage2.NativeTrapRun
open Isa Backend.Rv64 NativeBootstrap NativePhysical

/-- Even snapshot accesses not needed for a particular application are framed. -/
theorem Frame.cells {b final} (frame : Frame b final) : ramCells final = ramCells b :=
  funext frame.data

/-- The payload registers are sampled at ECALL, not after the monitor has
clobbered them. The same mapped memory values are available after shutdown.
The chosen payload trace and count are independent of both the counter and
the subsequently chosen environment. -/
def Runnable (p : Stmt) (file : Artifact.Bytes) : Prop :=
  ∀ {text m u c}, (∀ x ∈ text, x < 2^64) → Corresponds m (initialTarget text) →
    ReachableSafe (compile p) Resource.memoryEnd 0 (initialForm text) →
    AvoidsUART (compile p) (initialForm text) → Eval p (initialForm text) u c →
    ∃ v b n, SRun (compile p) Resource.memoryEnd 0 (initialForm text) (compile p).length u c n ∧
      Observes u v b ∧ ∀ counter world, Reliable world → ∃ final,
        Live world file text m counter (start (compile p) (compile p).length) n v b final ∧
        Observes u v final

end FormLang.Stage2.NativeTrapRun

namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativePhysical NativeTrapRun

/-- For an abstract application the fit bound is separate. Both emitted
compiler images and successfully installed files discharge it below. -/
theorem Application.live {p file} (app : Application p file) (fit : Fits file) :
    Runnable p file := by
  intro text m u c small init safe guard ev
  obtain ⟨v, b, n, path, out, done, booted⟩ :=
    app.forward small (place_corresponds fit init) safe guard ev
  refine ⟨v, b, n, path, out, ?_⟩
  intro counter world hw
  obtain ⟨final, live⟩ := (booted counter).live fit done hw
  exact ⟨final, live, live.frame.observes out⟩

/-- Conversely, the payload in *any* such cold trace, even before assuming
device acceptance, reflects a terminating source evaluation. -/
theorem Application.reflect_trace {p file text m counter pc n v b final route}
    (app : Application p file) (wf : AsmWF p) (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds m (initialTarget text))
    (safe : ReachableSafe (compile p) Resource.memoryEnd 0 (initialForm text))
    (guard : AvoidsUART (compile p) (initialForm text))
    (trace : Trace route file text m counter pc n v b final) :
    pc = start (compile p) (compile p).length ∧ ∃ u c, Eval p (initialForm text) u c ∧
      SRun (compile p) Resource.memoryEnd 0 (initialForm text) (compile p).length u c n ∧
      Observes u v final := by
  obtain ⟨eq, u, c, ev, path, out⟩ := app.backward wf (initial_rel _ small)
    (place_corresponds trace.fits init) safe guard trace.payload
  exact ⟨Int.ofNat_inj.mp eq, u, c, ev, path, trace.frame.observes out⟩

/-- Recover segment separation from the host's actual ELF cursor check.
No bound on unrelated files in the directory is needed. -/
theorem Delivered.live {p dir req cells size} (post : Delivered p dir req cells size)
    (installed : (HostFile.install dir req cells size).1 = true) :
    ∃ file, (HostFile.install dir req cells size).2 req.name = some file ∧
      file = output cells ∧ req.check file ∧ Application p file ∧ Runnable p file := by
  obtain ⟨file, entry, same, checked, app⟩ := post.2.2 installed
  have cap := ((HostFile.install_exact dir req cells size).1.mp installed).2.1.2
  have fit : Fits file := by
    rw [Fits, same, List.length_drop, NativePublication.output_length, NativePublication.count]
    rw [show NativeElf.payload = NativeElf.base + 0x1400 from rfl, NativeElf.maxWords] at cap
    unfold DIGITS
    omega
  exact ⟨file, entry, same, checked, app, app.live fit⟩

theorem CompilerRun.fits {img data v n} (exec : CompilerRun img data v n) :
    Fits (elf img).data.toList := by
  obtain ⟨xs, _, len, words⟩ := seed_lowered
  have imageEq := NativeElf.image_eq _ _ words (by rw [List.length_map, len]; decide)
  rw [Except.ok.inj (exec.seed.symm.trans imageEq)]
  exact image_fits (xs := xs) (by rw [len]; decide)

/-- Works for an arbitrary physical input representing the same data cells,
including arbitrary boot-independent contents of the scratch area. -/
theorem CompilerRun.live_from {img data v n m world} (exec : CompilerRun img data v n)
    (init : Corresponds m (initialTarget (Artifact.codes data))) (counter : Nat) (ok : Reliable world) :
    ∃ b final, Live world (elf img).data.toList (Artifact.codes data) m counter 5554 n v b final ∧
      Corresponds final v := by
  obtain ⟨b, halt, mem⟩ := exec.ram _ (place_corresponds exec.fits init)
  obtain ⟨final, live⟩ := (exec.boot counter).live exec.fits halt ok
  exact ⟨b, final, live, live.frame.corresponds mem⟩

/-- No compiler-side address, scratch, input relation or readback premise. -/
theorem CompilerRun.live {img data v n world} (exec : CompilerRun img data v n)
    (counter : Nat) (ok : Reliable world) :
    ∃ b final, Live world (elf img).data.toList (Artifact.codes data)
      (snapshot (Artifact.framed data)) counter 5554 n v b final ∧ Corresponds final v := by
  apply exec.live_from _ counter ok
  apply injected_entry (framed_injected data)
  intro x hx
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.lt_trans byte.toNat_lt (by decide)

/-- One compiler run serves the Form cursor, stage extractor and host install.
The directory result identifies a runnable image **at the requested name**.
Its independent input, environment and count are quantified inside `Runnable`.
An ECALL or shutdown alone is not taken as evidence of a successful install. -/
theorem read_build_live {o cs p xs world} (source : HostFile.source o = some cs)
    (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (counter : Nat) (hw : Reliable world) :
    ∃ img v n b final, CompilerRun img o.contents v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed o.contents)) counter 5554 n v b final ∧
      Corresponds final v ∧ isaSnapshot (ramCells final) = assemble (compile p) ∧
      NativeFileProtocol.extract (ramCells final) o.contents.length = some (compilerImage xs).data.toList ∧
      HostFile.candidate (ramCells final) o.contents.length = some (compilerImage xs).data.toList ∧
      ∀ dir req, Delivered p dir req (ramCells final) o.contents.length ∧
        let result := HostFile.install dir req (ramCells final) o.contents.length
        result.1 = true → result.2 req.name = some (compilerImage xs).data.toList ∧
          Runnable p (compilerImage xs).data.toList := by
  obtain ⟨rfl, span⟩ := HostFile.source_exact source
  obtain ⟨img, v, n, exec, records, commit, _⟩ := compile_dual span hp fit ok size
  obtain ⟨b, final, live, mem⟩ := exec.live counter hw
  have posted := commit.ram mem
  refine ⟨img, v, n, b, final, exec, live, mem, (records.ram mem).snapshot, posted.extract,
    HostFile.candidate_exact.mpr posted.valid, ?_⟩
  intro dir req
  have app := application_correct ok size
  refine ⟨deliver posted app dir req, ?_⟩
  dsimp only
  intro success
  have installed := (HostFile.install_commit posted dir req).2
  exact ⟨installed.trans (ite_eq_left success), app.live (image_fits size)⟩

end FormLang.Stage2.NativeBootstrap
