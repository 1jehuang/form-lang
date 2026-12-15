import FormLang.Stage2.NativePhysical

/-! Sequential execution of a decoded RV64 payload against byte RAM. Fetch
and control flow are those of `RSteps`. Data accesses use the static walk
and the non-interference and permission assumptions of `NativePhysical`.
The count excludes the terminating `ecall` and does not measure cycles. -/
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

private theorem set_shadow (s : RSt) (v : Nat → Nat) (rd value : Nat) :
    { s.set rd value with mem := v } = ({ s with mem := v } : RSt).set rd value := by
  unfold RSt.set
  split <;> rfl

private theorem RamExec.with_shadow {i s m t b} (op : RamExec i s m t b) (v : Nat → Nat) :
    ∃ w, RamExec i { s with mem := v } m { t with mem := w } b := by
  cases i with
  | ld rd rs =>
    obtain ⟨p,h,rfl,rfl⟩ := op
    exact ⟨v,p,h,set_shadow ..,rfl⟩
  | sd src rs =>
    obtain ⟨p,h,rfl,rfl⟩ := op
    exact ⟨upd v (s.rd rs) (s.rd src),p,h,rfl,rfl⟩
  | _ =>
    obtain ⟨rfl,rfl⟩ := op
    exact ⟨v,by first | rfl | exact set_shadow ..,rfl⟩

/-- Replacing the entire initial word memory, even with an inconsistent
one, affects neither the final registers and PC nor any physical bytes. -/
theorem RamRun.with_shadow {P pc s m endPC t b n} (run : RamRun P pc s m endPC t b n)
    (v : Nat → Nat) : ∃ w, RamRun P pc { s with mem := v } m endPC { t with mem := w } b n := by
  induction run generalizing v with
  | refl => exact ⟨v,.refl⟩
  | @step pc s _ i q _ _ _ _ _ _ hf hn op _ ih =>
    obtain ⟨u,op'⟩ := op.with_shadow v
    obtain ⟨w,tail⟩ := ih u
    have hn' : next i pc { s with mem := v } = some q := by cases i <;> exact hn
    exact ⟨w,.step hf hn' op' tail⟩

/-- Even without the abstract guard, neither physical data instruction can
use a word in the UART page: the walk lands below the RAM data interval. -/
theorem Access.no_uart {a p} (lo : 0x1000 ≤ a) (hi : a < 0x1200) :
    ¬ Access (GP_VA + 8*a) p := by
  intro access
  have bound := access.2.2.1
  have eq : translate (GP_VA + 8*a) = some p := access.2.2.2.2 0 (by decide)
  rw [Nat.mul_comm 8 a,translate_uart lo hi,Option.some.injEq] at eq
  unfold UART_PA at eq
  unfold DATA_PA RAM at bound
  omega

theorem RamRun.frame {P pc s m endPC t b n addr} (run : RamRun P pc s m endPC t b n)
    (outside : addr < DATA_PA ∨ RAM + 0x10000000 ≤ addr) : b addr = m addr := by
  induction run with
  | refl => rfl
  | @step _ _ _ i _ _ _ _ _ _ _ _ _ op _ ih =>
    rw [ih]
    cases i with
    | ld _ _ => obtain ⟨_,_,_,rfl⟩ := op; rfl
    | sd _ _ =>
      obtain ⟨_,access,_,rfl⟩ := op
      apply store_frame
      exact outside.imp (fun h => Nat.lt_of_lt_of_le h access.2.2.1)
        (fun h => Nat.le_trans access.2.2.2.1 h)
    | _ => rw [op.2]

theorem Access.unique {va p q} (a : Access va p) (b : Access va q) : p = q :=
  Option.some.inj ((a.2.2.2.2 0 (by decide)).symm.trans (b.2.2.2.2 0 (by decide)))

theorem RamExec.unique {i s m t b u c} (a : RamExec i s m t b) (d : RamExec i s m u c) :
    t = u ∧ b = c := by
  cases i with
  | ld _ _ | sd _ _ =>
    obtain ⟨_,p,rfl,rfl⟩ := a
    obtain ⟨_,q,rfl,rfl⟩ := d
    cases p.unique q
    exact ⟨rfl,rfl⟩
  | _ => exact ⟨a.1.trans d.1.symm,a.2.trans d.2.symm⟩

/-- Determinism also compares runs of different lengths: the shorter run
leaves exactly the state from which the longer one continues. -/
theorem RamRun.suffix {P pc s m a t b n q u c k}
    (short : RamRun P pc s m a t b n) (long : RamRun P pc s m q u c k) (le : n ≤ k) :
    RamRun P a t b q u c (k-n) := by
  induction short generalizing k with
  | refl => exact long
  | step hf hn op _ ih =>
    cases long with
    | refl => omega
    | step hf' hn' op' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases Option.some.inj (hn.symm.trans hn')
      obtain ⟨rfl,rfl⟩ := op.unique op'
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih tail (Nat.le_of_succ_le_succ le)

theorem RamRun.unique {P pc s m a t b n q u c}
    (left : RamRun P pc s m a t b n) (right : RamRun P pc s m q u c n) :
    a = q ∧ t = u ∧ b = c := by
  have rest := left.suffix right (Nat.le_refl n)
  rw [Nat.sub_self] at rest
  cases rest
  exact ⟨rfl,rfl,rfl⟩

private theorem RamRun.from_halt {P pc s m a t b n} (run : RamRun P pc s m a t b n)
    (halt : fetchR P pc = some .ecall) : n = 0 := by
  cases run with
  | refl => rfl
  | step hf hn _ _ =>
    cases Option.some.inj (halt.symm.trans hf)
    simp [next] at hn

/-- Two executions reaching `ecall` agree even on the retirement count.
No mapping or correspondence hypothesis is needed for uniqueness. -/
theorem RamRun.unique_halted {P pc s m a t b n q u c k}
    (left : RamRun P pc s m a t b n) (right : RamRun P pc s m q u c k)
    (h₁ : fetchR P a = some .ecall) (h₂ : fetchR P q = some .ecall) :
    n = k ∧ a = q ∧ t = u ∧ b = c := by
  have eq : n = k := by
    rcases Nat.le_total n k with le | le
    · have := (left.suffix right le).from_halt h₁
      omega
    · have := (right.suffix left le).from_halt h₂
      omega
  subst k
  exact ⟨rfl,left.unique right⟩

end FormLang.Stage2.NativePhysical
