import FormLang.Stage2.NativeBootBytes
import FormLang.Stage2.NativeBootStub
import FormLang.Stage2.NativeReboot
import FormLang.Stage2.NativeReport

/-! Cold execution of an emitted RV64 application. As in `NativeBootStub` and
`NativeMonitor`, assume uninterrupted execution with the modeled boot CSRs,
stable code and delivery of the S-mode ECALL to the installed M-mode handler.
`cold text` supplies the virtual word memory, not a physical RAM loading proof.
The report records issued MMIO stores, not device responses or elapsed time. -/
namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativeBootStub

/-- The PC counts words from the payload entry. ECALL saves the address of
the trapping instruction itself and does not retire (privileged ISA v1.12). -/
def applicationTrapCSR (t : State) (pc n csr : Nat) : Nat :=
  if csr = CSR_MCAUSE then 9
  else if csr = CSR_MEPC then t.pc + 4 * pc
  else if csr = CSR_MINSTRET then (t.retired + n) % W
  else t.csr csr

/-- The same file supplies the actual boot words, handler, tables and decoded
payload. `v` is the caller's payload result, not an existentially chosen state.
Dispatch preserves its entire memory. `NativeReport.Run` then uses the
monitor's separate byte-scratch interpretation of memory. -/
def ApplicationBoot (file : Artifact.Bytes) (text : List Nat) (counter pc n : Nat) (v : RSt) : Prop :=
  ∃ ws P t u last,
    NativeLoader.load file = some ⟨RAM, RAM,
      stubBytes (boot (RAM + 0x800)) ++ stubBytes handler ++
      pageTables.toList.flatMap (le · 8) ++ words32 ws⟩ ∧
    bootWords file = some (boot (RAM + 0x800)) ∧ handlerWords file = some handler ∧
    tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]) ∧
    decodePayload file = some P ∧
    run (boot (RAM + 0x800)) (reset (cold text) counter) = some t ∧
    NativeBootStub.Ready (cold text) t ∧
    RSteps P 0 t.cpu (pc : Int) v n ∧ fetchR P (pc : Int) = some .ecall ∧
    applicationTrapCSR t pc n CSR_MEPC = PAYLOAD + 4 * pc ∧
    NativeMonitor.Steps handler (applicationTrapCSR t pc n) 0 v 142 u 7 ∧
    u.mem = v.mem ∧ u.rd 11 = UART_PA ∧ u.rd 9 = 9 ∧ u.rd 10 = 9 ∧
    u.rd 8 = (n + 4) % W ∧
    NativeReport.Run 142 u 199 last (NativeReport.output ((n + 4) % W))

private theorem step_retired {w s t} (h : step w s = some t) :
    t.retired = s.retired + 1 := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  · split at h
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq; rfl
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> cases h <;> rfl

private theorem run_retired {words : List Nat} {s t : State} (h : run words s = some t) :
    t.retired = s.retired + words.length := by
  obtain ⟨u, exec, rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  change u.retired = _
  induction words generalizing s with
  | nil => cases exec; rfl
  | cons w words ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at exec
    obtain ⟨v, first, rest⟩ := exec
    rw [ih rest, step_retired first, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The saved sample precedes four retiring boot instructions, including the
sample itself. Subtraction cancels the starting count even across wraparound. -/
private theorem report_delta {s t} (ready : NativeBootStub.Ready s t) (lo : 4 ≤ t.retired)
    (n : Nat) : wr ((↑((t.retired + n) % W) : Int) - t.csr CSR_MSCRATCH) = (n + 4) % W := by
  rw [ready.sample, wr, Int.natCast_emod, Int.natCast_emod, Int.cast_ofNat_Int, ← Int.sub_emod,
    show (↑(t.retired + n) : Int) - ↑(t.retired - 4) = ↑(n + 4) by omega]
  rfl

/-- Boot and report the decoded execution for any initial retired counter. -/
theorem application_boot {xs : List RInstr} {text : List Nat} {pc n : Nat} {v : RSt}
    (size : xs.length * 4 ≤ 0xec000)
    (run : RSteps (xs.map NativeDecode.canonical) 0 (initialTarget text) (pc : Int) v n)
    (halt : fetchR (xs.map NativeDecode.canonical) (pc : Int) = some .ecall)
    (dec : decodePayload (compilerImage xs).data.toList = some (xs.map NativeDecode.canonical))
    (counter : Nat) : ApplicationBoot (compilerImage xs).data.toList text counter pc n v := by
  obtain ⟨t, start, ready⟩ := boot_correct (cold text) counter
  have lo : 4 ≤ t.retired := by
    rw [run_retired start]
    exact Nat.le_trans (by decide : 4 ≤ (boot (RAM + 0x800)).length) (Nat.le_add_left _ _)
  obtain ⟨u, dispatch, delta, uart, cause, nine, mem⟩ :=
    NativeMonitor.handler_dispatch (applicationTrapCSR t pc n) v
  have count : u.rd 8 = (n + 4) % W := delta.trans (report_delta ready lo n)
  obtain ⟨last, report⟩ := NativeReport.success u uart (by rw [count]; exact Nat.mod_lt _ (by decide))
  rw [count] at report
  refine ⟨_, _, t, u, last, compiler_layout xs size, reload_boot xs size, reload_handler xs size,
    reload_tables xs size, dec, start, ready, ?_, halt, ?_, dispatch, mem, uart, cause, nine,
    count, report⟩
  · rw [ready.entry]; exact run
  · exact congrArg (· + 4 * pc) ready.pc

end FormLang.Stage2.NativeBootstrap
