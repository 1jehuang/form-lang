import FormLang.Stage2.NativeLiveMapping

/-! Data effects of one RV64 scalar payload instruction. The byte memory is
both the source of translation and the memory actually read or updated.
Assume a single uninterrupted S-mode hart, coherent LE RAM, no other writers
or faults, and the translation environment of `NativeLive.walk`. No result
about instruction fetch, MMIO or timing is needed here. -/
namespace FormLang.Stage2.NativeLive
open Isa Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun

/-- Only alignment, exclusion of the virtual UART page, and the result of a
single live walk at the effective address. No physical bounds or preservation
check. The remaining seven translations will follow from the installed bytes. -/
def DataAccess (t : NativeBootStub.State) (m : Bytes) (va p : Nat) : Prop :=
  va % 8 = 0 ∧ (va < GP_VA + 0x8000 ∨ GP_VA + 0x9000 ≤ va) ∧
    walk (t.csr CSR_SATP) m va = some p

/-- `t` supplies the boot CSR state, not an oracle for the data path. LD
never consults the shadow word memory. SD mutates the current byte RAM. -/
def Exec (t : NativeBootStub.State) (i : RInstr) (s : RSt) (m : Bytes) (u : RSt) (b : Bytes) : Prop :=
  match i with
  | .ld rd rs => ∃ p, DataAccess t m (s.rd rs) p ∧ u = s.set rd (readLE m p 8) ∧ b = m
  | .sd src rs => ∃ p, DataAccess t m (s.rd rs) p ∧
      u = { s with mem := upd s.mem (s.rd rs) (s.rd src) } ∧ b = store m p (s.rd src)
  | _ => u = exec1 i s ∧ b = m

private theorem located {va p} (align : va % 8 = 0) (hit : NativeMapping.translate va = some p) :
    ∃ a, a < 0x1000000 ∧ va = GP_VA + 8*a := by
  have range := translate_range hit
  refine ⟨(va-GP_VA)/8, ?_, ?_⟩ <;> unfold GP_VA at * <;> omega

/-- Successful live accesses recover the whole eight-byte `Access` footprint
including the physical address range. Conversely, no physical access of the
static semantics is lost by requiring the live walk and excluding UART. -/
theorem access_iff {file m reset t va p} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) : DataAccess t m va p ↔ Access va p := by
  rw [DataAccess, walk_eq image tables ready]
  constructor
  · rintro ⟨align, guard, hit⟩
    obtain ⟨a, bound, rfl⟩ := located align hit
    have mapped : NativeMapping.Mapped a := ⟨bound, by omega⟩
    rw [Nat.mul_comm 8 a, NativeMapping.translate_word mapped, Option.some.injEq] at hit
    rw [← hit]
    exact mapped_access mapped
  · intro access
    have hit : NativeMapping.translate va = some p := access.2.2.2.2 0 (by decide)
    refine ⟨access.1, ?_, hit⟩
    obtain ⟨a, _, rfl⟩ := located access.1 hit
    by_cases safe : a < 0x1000 ∨ 0x1200 ≤ a
    · omega
    exact False.elim (Access.no_uart (by omega) (by omega) access)

theorem DataAccess.bytes {file m reset t va p} (access : DataAccess t m va p)
    (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) :
    ∀ d < 8, walk (t.csr CSR_SATP) m (va+d) = some (p+d) := by
  intro d hd
  rw [walk_eq image tables ready]
  exact ((access_iff image tables ready).mp access).2.2.2.2 d hd

theorem exec_iff {file m reset t i s u b} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) : Exec t i s m u b ↔ RamExec i s m u b := by
  cases i with
  | ld _ _ | sd _ _ => simp only [Exec, RamExec, access_iff image tables ready]
  | _ => rfl

/-- A store can affect neither a table byte nor a code byte. This holds for
arbitrary stored values, not just for compiler outputs. -/
theorem exec_frame {file m reset t i s u b addr} (image : Resident file m)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (op : Exec t i s m u b)
    (out : addr < DATA_PA ∨ RAM + 0x10000000 ≤ addr) : b addr = m addr := by
  cases i with
  | ld _ _ => obtain ⟨_, _, _, rfl⟩ := op; rfl
  | sd _ _ =>
    obtain ⟨p, access, _, rfl⟩ := op
    have phys := (access_iff image tables ready).mp access
    exact store_frame (out.imp (fun h => Nat.lt_of_lt_of_le h phys.2.2.1)
      (fun h => Nat.le_trans phys.2.2.2.1 h))
  | _ => rw [op.2]

theorem exec_resident {file m reset t i s u b} (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (op : Exec t i s m u b) : Resident file b := by
  intro j x get
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
  unfold Fits at fit
  have : DIGITS ≤ DATA_PA := by decide
  exact (exec_frame image tables ready op (.inl (by omega))).trans (image j x get)

end FormLang.Stage2.NativeLive
