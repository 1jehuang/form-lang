import FormLang.Stage2.NativeLiveExec

/-! Live translation along an arbitrary physical payload trace, including
prefixes of nonterminating programs. We retain the actual PC, registers,
bytes and count of `RamRun`. Each numbered transition is split out with
its prefix and suffix and shown to execute by `NativeLive.Exec`. This
module uses the decoded-list fetch of `RamRun`, not a TLB or timing model. -/
namespace FormLang.Stage2.NativeLive
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun

/-- The entire image region before scratch is unchanged from `m`. In
particular every PTE is read from the *current* RAM `b`. -/
structure Intact (t : NativeBootStub.State) (file : Artifact.Bytes) (m b : Bytes) : Prop where
  bytes : ∀ a < DIGITS, b a = m a
  resident : Resident file b
  ptes : ∀ i < 1536, readLE b (ROOT + 8*i) 8 = pageTables.toList[i]?.getD 0
  translation : ∀ va, walk (t.csr CSR_SATP) b va = NativeMapping.translate va

private theorem intact_of_frame {file reset t m b} (image : Resident file b)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (same : ∀ a < DIGITS, b a = m a) :
    Intact t file m b :=
  ⟨same, image, fun _ hi => read_pte image tables hi, walk_eq image tables ready⟩

/-- Holds at the end of *any* prefix, without a halting assumption or a
prior invariant on the intervening states. -/
theorem intact {file reset t P pc s m q v b n} (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (path : RamRun P pc s m q v b n) :
    Intact t file m b :=
  intact_of_frame (image.payload fit path) tables ready fun _ h =>
    path.frame (.inl (Nat.lt_of_lt_of_le h (by decide)))

/-- Even for an independently specified live instruction, preservation follows
from its actual store address. The rule itself has no image-frame premise. -/
theorem Intact.step {file reset t m c i s u b} (before : Intact t file m c) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (op : Exec t i s c u b) : Intact t file m b := by
  apply intact_of_frame (exec_resident before.resident fit tables ready op) tables ready
  intro a h
  exact (exec_frame before.resident tables ready op
    (.inl (Nat.lt_of_lt_of_le h (by decide)))).trans (before.bytes a h)

/-- M-mode reporting only changes scratch. This checks the surviving image
using the payload's SATP, not an assertion that M-mode uses that translation. -/
theorem Intact.report {file reset t m b final} (before : Intact t file m b) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (frame : Frame b final) : Intact t file m final :=
  intact_of_frame (before.resident.report fit frame) tables ready fun a h =>
    (frame a (.inl h)).trans (before.bytes a h)

private theorem split_step {P pc s m q v b n k} (path : RamRun P pc s m q v b n) (lt : k < n) :
    ∃ x u c i y w d, RamRun P pc s m x u c k ∧ fetchR P x = some i ∧
      next i x u = some y ∧ RamExec i u c w d ∧ RamRun P y w d q v b (n-(k+1)) := by
  induction path generalizing k with
  | refl => omega
  | step fetch next op tail ih =>
    cases k with
    | zero => exact ⟨_, _, _, _, _, _, _, .refl, fetch, next, op, tail⟩
    | succ k =>
      obtain ⟨_, _, _, _, _, _, _, pre, read, branch, action, rest⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨_, _, _, _, _, _, _, .step fetch next op pre, read, branch, action, rest⟩

/-- A witness for each actual step, not a precondition on the trace. Both
rules act on the same pre/post states and the suffix consumes the latter.
The explicit endpoints also cover a zero-length path. -/
structure Throughout (t : NativeBootStub.State) (file : Artifact.Bytes) (P : List RInstr)
    (pc : Int) (s : RSt) (m : Bytes) (q : Int) (v : RSt) (b : Bytes) (n : Nat) : Prop where
  path : RamRun P pc s m q v b n
  initial : Intact t file m m
  result : Intact t file m b
  step : ∀ k < n, ∃ x u c i y w d, RamRun P pc s m x u c k ∧
    fetchR P x = some i ∧ next i x u = some y ∧ RamExec i u c w d ∧ Exec t i u c w d ∧
    RamRun P y w d q v b (n-(k+1)) ∧ Intact t file m c ∧ Intact t file m d

theorem throughout {file reset t P pc s m q v b n} (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (path : RamRun P pc s m q v b n) :
    Throughout t file P pc s m q v b n := by
  refine ⟨path, intact_of_frame image tables ready (fun _ _ => rfl),
    intact image fit tables ready path, ?_⟩
  intro k lt
  obtain ⟨_, _, _, _, _, _, _, pre, fetch, branch, op, rest⟩ := split_step path lt
  have before := intact image fit tables ready pre
  have live := (exec_iff before.resident tables ready).mpr op
  exact ⟨_, _, _, _, _, _, _, pre, fetch, branch, op, live, rest, before,
    before.step fit tables ready live⟩

/-- The usual local operand conditions suffice for an arbitrary number of
retired instructions. No hypotheses about physical addresses, instruction
locations in the data tables, or intermediate memory snapshots. -/
theorem realize {file reset t P pc s m q v n} (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) (path : RSteps P pc s q v n)
    (safe : MappedRun P pc s n) (init : Corresponds m s) :
    ∃ b, Throughout t file P pc s m q v b n ∧ Corresponds b v := by
  obtain ⟨b, physical, final⟩ := NativePhysical.realize path safe init
  exact ⟨b, throughout image fit tables ready physical, final⟩

end FormLang.Stage2.NativeLive

namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativePhysical NativeTrapRun NativeLive

/-- For every physical halt the decoded program, ECALL site, state and
retirement count coincide with the trace checked against live translations. -/
theorem RamHalt.live_data {file reset t s m pc v b n} (halt : RamHalt file s m pc v b n)
    (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (ready : NativeBootStub.Ready reset t) :
    ∃ P, decodePayload file = some P ∧ Throughout t file P 0 s m pc v b n ∧
      fetchR P pc = some .ecall := by
  obtain ⟨P, dec, path, stop⟩ := halt
  exact ⟨P, dec, throughout image fit tables ready path, stop⟩

end FormLang.Stage2.NativeBootstrap
