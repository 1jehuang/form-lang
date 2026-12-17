import FormLang.Stage2.NativeFetch
import FormLang.Stage2.NativeTrapRun

/-! The scalar file consumer with live instruction and data translation.
Use the same reset, coherent non-interfering single-hart memory, Sv39/PMP,
uninterrupted execution and device contracts as `NativeFetch`, `NativeLive`
and `NativeTrapRun`. In particular no stale translations or asynchronous
faults are modeled. File installation uses the existing host model. No
claim about physical platforms, host syscall execution or cycle counts. -/
namespace FormLang.Stage2.NativeLive
open Isa Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun

/-- One boot state from the installed physical bytes supplies both SATP and
the trap vector. The joint machine takes no program argument. The decoded
program below witnesses agreement at every transition, not an input to
`NativeFetch.Halt`. Scratch writes leave the tables and code intact. -/
def Cold (route : Delivery) (file : Artifact.Bytes) (text : List Nat) (m : Bytes)
    (counter pc n : Nat) (v : RSt) (b final : Bytes) : Prop :=
  ∃ t a P, NativeFetch.coldStart text (place file m) counter = some t ∧
    Arrival route text counter pc n v b t a ∧
    NativeFetch.Halt t t.cpu (place file m) pc v b n ∧ NativeFetch.Fetched t b pc .ecall ∧
    decodePayload file = some P ∧ Throughout t file P 0 t.cpu (place file m) pc v b n ∧
    fetchR P pc = some .ecall ∧ Intact t file (place file m) final

/-- Strengthen `Runnable` at the existing independent application input and
world quantifiers. No new precondition on boot bytes, table contents, or
intermediate physical states is imposed on the client. -/
def Consumer (p : Stmt) (file : Artifact.Bytes) : Prop :=
  ∀ {text m u c}, (∀ x ∈ text, x < 2^64) → Corresponds m (initialTarget text) →
    ReachableSafe (compile p) Resource.memoryEnd 0 (initialForm text) →
    AvoidsUART (compile p) (initialForm text) → Eval p (initialForm text) u c →
    ∃ v b n, SRun (compile p) Resource.memoryEnd 0 (initialForm text) (compile p).length u c n ∧
      Observes u v b ∧ ∀ counter world, Reliable world → ∃ final,
        Live world file text m counter (start (compile p) (compile p).length) n v b final ∧
        Cold world.route file text m counter (start (compile p) (compile p).length) n v b final ∧
        Observes u v final

private theorem root_valid {satp m va p} (hit : walk satp m va = some p) :
    (m (root satp + 8)).toNat = 1 := by
  rw [walk] at hit
  split at hit
  · rename_i window
    rw [window.2, show 1 % 512 = 1 from rfl] at hit
    obtain ⟨r, read, step⟩ := Option.bind_eq_some_iff.mp hit
    split at step
    · rename_i tag
      clear hit step window
      dsimp only [entry] at read
      split at read
      · rw [← Option.some.inj read, readLE] at tag
        have := (m (root satp + 8*1)).toNat_lt
        change (m (root satp + 8*1)).toNat = 1
        omega
      · cases read
    · cases step
  · cases hit

/-- Negative control for the no-other-writers boundary. The installed root's
low byte is exactly V. Clearing it changes neither payload nor data, but
abolishes all successful walks, even with the same boot CSR configuration.
This external perturbation is not a transition of the scalar payload. -/
theorem valid_bit {xs : List RInstr} (size : xs.length * 4 ≤ 0xec000)
    (text : List Nat) (m : Bytes) (counter : Nat) :
    let b := place (compilerImage xs).data.toList m
    let lost : Bytes := fun a => if a = ROOT + 8 then 0 else b a
    ∃ t, NativeFetch.coldStart text b counter = some t ∧
      (b (ROOT + 8)).toNat = 1 ∧ (∀ a, a ≠ ROOT + 8 → lost a = b a) ∧
      (∀ a, NativeMapping.Mapped a → walk (t.csr CSR_SATP) b (GP_VA + a*8) = some (wordPA a)) ∧
      ∀ va, walk (t.csr CSR_SATP) lost va = none := by
  intro b lost
  have image : Resident (compilerImage xs).data.toList b := placed _ _
  obtain ⟨t, start, ready⟩ := NativeFetch.cold_start image (reload_boot xs size) text counter
  have good (a : Nat) (h : NativeMapping.Mapped a) :
      walk (t.csr CSR_SATP) b (GP_VA + a*8) = some (wordPA a) :=
    (walk_eq image (reload_tables xs size) ready _).trans (NativeMapping.translate_word h)
  have valid := root_valid (good 0 (by unfold NativeMapping.Mapped; decide))
  rw [boot_root ready] at valid
  refine ⟨t, start, valid, fun _ h => ite_eq_right h, good, ?_⟩
  intro va
  cases hit : walk (t.csr CSR_SATP) lost va with
  | none => rfl
  | some p =>
    have tag := root_valid hit
    rw [boot_root ready, show (lost (ROOT + 8)).toNat = 0 by simp [lost]] at tag
    exact False.elim (Nat.zero_ne_one tag)

end FormLang.Stage2.NativeLive

namespace FormLang.Stage2.NativeTrapRun
open Backend.Rv64 NativeBootstrap NativePhysical NativeLive

/-- Neither device acceptance nor a lowerer witness is required. Use the
very `Arrival` of this trace and its RAM at ECALL, not a second run with
potentially different reset or dispatch state. -/
theorem Trace.live_data {route file text m counter pc n v b final}
    (trace : Trace route file text m counter pc n v b final) :
    Cold route file text m counter pc n v b final := by
  obtain ⟨t, a, _, _, arr, _⟩ := trace.execution
  have image := placed file m
  have start := (NativeFetch.cold_start_eq image trace.bootRead text counter).trans arr.start
  have halt : RamHalt file t.cpu (place file m) pc v b n := by
    rw [arr.ready.entry]; exact trace.payload
  obtain ⟨P, dec, path, stop⟩ := halt.live_data image trace.fits trace.tablesRead arr.ready
  exact ⟨t, a, P, start, arr,
    NativeFetch.of_halt arr.ready image trace.fits trace.tablesRead halt,
    NativeFetch.after_halt arr.ready image trace.fits trace.tablesRead halt,
    dec, path, stop, path.result.report trace.fits trace.tablesRead arr.ready trace.frame⟩

theorem Live.live_data {world file text m counter pc n v b final}
    (live : Live world file text m counter pc n v b final) :
    Cold world.route file text m counter pc n v b final := live.toTrace.live_data

theorem Runnable.live_data {p file} (app : Runnable p file) : Consumer p file := by
  intro text m u c small init safe guard ev
  obtain ⟨v, b, n, run, out, cold⟩ := app small init safe guard ev
  refine ⟨v, b, n, run, out, ?_⟩
  intro counter world hw
  obtain ⟨final, live, observed⟩ := cold counter world hw
  exact ⟨final, live, live.live_data, observed⟩

end FormLang.Stage2.NativeTrapRun

namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativePhysical NativeTrapRun NativeLive

/-- Read the file at the requested name after successful installation.
Its fresh RAM is independent of the compiler's physical memory. -/
theorem Delivered.live_data {p dir req cells size} (post : Delivered p dir req cells size)
    (installed : (HostFile.install dir req cells size).1 = true) :
    ∃ file, (HostFile.install dir req cells size).2 req.name = some file ∧
      file = output cells ∧ req.check file ∧ Application p file ∧ Runnable p file ∧ Consumer p file := by
  obtain ⟨file, entry, same, checked, app, runnable⟩ := post.live installed
  exact ⟨file, entry, same, checked, app, runnable, runnable.live_data⟩

/-- Apply the same physical translation result twice: first to the compiler
on the supplied source and then to its installed scalar application. -/
theorem read_build_live_data {o cs p xs world} (source : HostFile.source o = some cs)
    (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (counter : Nat) (hw : Reliable world) :
    ∃ img v n b final, CompilerRun img o.contents v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed o.contents)) counter 5554 n v b final ∧
      Cold world.route (elf img).data.toList cs (snapshot (Artifact.framed o.contents)) counter 5554 n v b final ∧
      Corresponds final v ∧ ∀ dir req, Delivered p dir req (ramCells final) o.contents.length ∧
        let result := HostFile.install dir req (ramCells final) o.contents.length
        result.1 = true → result.2 req.name = some (compilerImage xs).data.toList ∧
          Consumer p (compilerImage xs).data.toList := by
  obtain ⟨img, v, n, b, final, run, live, mem, _, _, _, post⟩ :=
    read_build_live source hp fit ok size counter hw
  refine ⟨img, v, n, b, final, run, live, live.live_data, mem, ?_⟩
  intro dir req
  refine ⟨(post dir req).1, ?_⟩
  dsimp only
  intro success
  obtain ⟨entry, runnable⟩ := (post dir req).2 success
  exact ⟨entry, runnable.live_data⟩

end FormLang.Stage2.NativeBootstrap
