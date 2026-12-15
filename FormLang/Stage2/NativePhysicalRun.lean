import FormLang.Stage2.NativePhysical

/-! Sequential execution of a decoded RV64 payload against byte RAM. Fetch
and control flow are those of `RSteps`. Data accesses use the static walk
and the non-interference and permission assumptions of `NativePhysical`.
The count excludes the terminating `ecall`, not a hardware cycle count. -/
namespace FormLang.Stage2.NativePhysical
open Isa Backend.Rv64 NativeMapping NativeBootstrap

/-- Only the effective address of an executed load/store must name a mapped
word. `RSt` has unbounded registers, so a stored value must also fit. -/
def MappedOp : RInstr → RSt → Prop
  | .ld _ rs, s => ∃ a, Mapped a ∧ s.rd rs = GP_VA + 8*a
  | .sd src rs, s => (∃ a, Mapped a ∧ s.rd rs = GP_VA + 8*a) ∧ s.rd src < 2^64
  | _, _ => True

/-- A local condition on each reached operand before instruction `n`.
The endpoint indices match `RSteps` but are not inspected: neither a run
nor any property of the final state is required to establish this guard. -/
def MappedRun (P : List RInstr) (pc : Int) (s : RSt) (_endPC : Int) (_t : RSt) (n : Nat) : Prop :=
  ∀ {q u k i}, RSteps P pc s q u k → k < n → fetchR P q = some i → MappedOp i u

/-- Physical data effects. `Access` checks translation of all eight bytes.
The word memory in `RSt` is a write-only shadow: loads use only `m` and
stores update both the shadow and the actual little-endian bytes. -/
def RamExec (i : RInstr) (s : RSt) (m : Bytes) (t : RSt) (m' : Bytes) : Prop :=
  match i with
  | .ld rd rs => ∃ p, Access (s.rd rs) p ∧ t = s.set rd (readLE m p 8) ∧ m' = m
  | .sd src rs => ∃ p, Access (s.rd rs) p ∧
      t = { s with mem := upd s.mem (s.rd rs) (s.rd src) } ∧ m' = store m p (s.rd src)
  | _ => t = exec1 i s ∧ m' = m

/-- The operational semantics do not assume word/byte correspondence. -/
inductive RamRun (P : List RInstr) : Int → RSt → Bytes → Int → RSt → Bytes → Nat → Prop where
  | refl {pc s m} : RamRun P pc s m pc s m 0
  | step {pc s m i q u b endPC t m' n} : fetchR P pc = some i → next i pc s = some q →
      RamExec i s m u b → RamRun P q u b endPC t m' n → RamRun P pc s m endPC t m' (n+1)

private theorem same_memory {m s t} (h : Corresponds m s) (eq : t.mem = s.mem) :
    Corresponds m t := by
  intro a ha
  unfold targetMemory
  rw [eq]
  exact h a ha

theorem realize_op {i s m} (safe : MappedOp i s) (init : Corresponds m s) :
    ∃ m', RamExec i s m (exec1 i s) m' ∧ Corresponds m' (exec1 i s) := by
  cases i
  case ld rd rs =>
    obtain ⟨a,ha,addr⟩ := safe
    obtain ⟨access,eq,rel⟩ := load_exec (rd := rd) init ha addr
    exact ⟨m,⟨_,access,eq.symm,rfl⟩,rel⟩
  case sd src rs =>
    obtain ⟨⟨a,ha,addr⟩,small⟩ := safe
    obtain ⟨access,rel⟩ := store_exec init ha addr small
    exact ⟨_,⟨_,access,rfl,rfl⟩,rel⟩
  all_goals exact ⟨m,⟨rfl,rfl⟩,same_memory init (by simp only [exec1,set_mem])⟩

/-- Lift every retired instruction, preserving the exact count, control
flow and registers and maintaining correspondence on all mapped cells. -/
theorem realize {P pc s m endPC t n} (run : RSteps P pc s endPC t n)
    (safe : MappedRun P pc s endPC t n) (init : Corresponds m s) :
    ∃ m', RamRun P pc s m endPC t m' n ∧ Corresponds m' t := by
  induction run generalizing m with
  | refl => exact ⟨m,.refl,init⟩
  | step hf hn _ ih =>
    obtain ⟨b,op,rel⟩ := realize_op (safe .refl (Nat.zero_lt_succ _) hf) init
    obtain ⟨m',tail,final⟩ := ih (fun path lt read =>
      safe (.step hf hn path) (Nat.succ_lt_succ lt) read) rel
    exact ⟨m',.step hf hn op tail,final⟩

end FormLang.Stage2.NativePhysical
