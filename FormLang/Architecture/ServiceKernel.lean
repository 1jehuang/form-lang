import FormLang.Architecture.ServiceLane
import FormLang.Architecture.PairedImage

/-! One Form ISA state and one quota invariant across mixed SERVICE calls.
The caller supplies ABI registers and separates writable buffers from the
protected rows. This is not a proof of the handwritten caller or of x86 runs. -/
namespace FormLang.Architecture.ServiceKernel
open Isa Sys KAdmission ServiceLane

inductive Action (n : Nat) where
  | dispatch | invoke | reset
  | account (i : Fin n) (op : Op)
  deriving DecidableEq

variable {n : Nat} (cap : n ≤ 65536)

def program : Action n → Sys Unit
  | .dispatch => PairedProcedures.source .dispatch
  | .invoke => PairedProcedures.source .invoke
  | .reset => PairedProcedures.source .reset
  | .account i op => do let _ ← transition (index cap i) false op; pure ()

def Outside (a : Nat) := ∀ t : Tenant, ∀ j, j < 7 → row t + j ≠ a

def enabled (s : MSt) : Action n → Prop
  | .dispatch => BootDispatch.separated s ∧ Outside (s.regs 0) ∧ Outside (s.regs 3)
  | .invoke => s.regs 0 < 256
  | .reset => ∀ a, s.regs 0 ≤ a → a < s.regs 0 + s.regs 1 → Outside a
  | .account .. => True

def effect : Action n → MSt → MSt → Cost Res → Prop
  | .dispatch => PairedProcedures.ensures .dispatch
  | .invoke => PairedProcedures.ensures .invoke
  | .reset => PairedProcedures.ensures .reset
  | .account i op => fun s u _ => Result (index cap i) false op s u ∧
      Valid u.mem ∧ Frame (index cap i) false s.mem u.mem

def Rows (s u : MSt) := ∀ t : Tenant, ∀ j, j < 7 → u.mem (row t+j) = s.mem (row t+j)

theorem rows_valid {s u : MSt} (v : Valid s.mem) (h : Rows s u) : Valid u.mem := by
  intro t
  have e (b : Bool) (k : Nat) (hk : k < 3) :
      u.mem (slot t b + k) = s.mem (slot t b + k) := by
    unfold slot; rw [Nat.add_assoc]; apply h; split <;> omega
  have base (b : Bool) := e b 0 (by decide)
  simp only [Nat.add_zero] at base
  have r := h t 0 (by decide)
  simp only [Nat.add_zero] at r
  simpa only [r, base, e _ 1 (by decide), e _ 2 (by decide)] using v t

theorem protected_rows {a : Action n} {s u c} (en : enabled s a)
    (post : effect cap a s u c) :
    match a with
    | .account i _ => Frame (index cap i) false s.mem u.mem
    | _ => Rows s u := by
  cases a with
  | account => exact post.2.2
  | invoke => intro t j _; rw [post.memory]
  | dispatch =>
    intro t j hj
    have h : BootDispatch.footprint s u := post.1
    rw [h]; simp [Isa.upd,en.2.1 t j hj,en.2.2 t j hj]
  | reset =>
    intro t j hj
    rw [post.1]
    exact ite_eq_right fun h => en _ h.1 h.2 t j hj rfl

def spec : Spec MSt (Action n) where
  init s := Valid s.mem
  safe s := Valid s.mem
  enabled := enabled
  next s a := effect cap a s
  initial _ h := h
  preserve s a u c v en post := by
    have h := protected_rows cap en post
    cases a with
    | account => exact post.2.1
    | _ => exact rows_valid v h

theorem implements : Implements (spec cap) id (program cap) := by
  intro s a v en
  change Valid s.mem at v
  change enabled s a at en
  change ∃ u c, Eval (gen (program cap a)) s u c ∧ effect cap a s u c
  have existing (r : PairedProcedures.Role) (ok : PairedProcedures.requires r s) :
      ∃ u c, Eval (gen (PairedProcedures.source r)) s u c ∧ PairedProcedures.ensures r s u c := by
    obtain ⟨u,c,run,post⟩ := PairedProcedures.implements r s () ((PairedProcedures.spec r).initial s ok) ok
    exact ⟨u,c,run,post.1⟩
  cases a with
  | dispatch => exact existing .dispatch en.1
  | invoke => exact existing .invoke en
  | reset => exact existing .reset trivial
  | account i op =>
    obtain ⟨u,c,run,_⟩ := transition_spec (index cap i) false op s
    exact ⟨u,c,run,machine_safe (t := index cap i) (b := false) (op := op) v (sys_correct _ run)⟩

def certified : Certified (spec cap) id := ⟨program cap, implements cap⟩

/-- No other action, including a rejected operation, can alter this tenant's row. -/
def Other (i : Fin n) : Action n → Prop
  | .account j _ => i ≠ j
  | _ => True

theorem peer {s u c} {a : Action n} (v : Valid s.mem) (en : enabled s a)
    (run : Run (program cap) s a u c) (i : Fin n) (ne : Other i a) (k : Nat) (hk : k < 7) :
    u.mem (row (index cap i)+k) = s.mem (row (index cap i)+k) := by
  have post := ((certified cap).checked.refines (s := s) (a := a) v en run).1
  have f := protected_rows cap en post
  cases a with
  | account j op => exact Frame.other f _ (distinct cap ne) k hk
  | _ => exact f _ k hk

/-- Longest path of a loop-free statement, including the nonzero jump. -/
private def longest : Stmt → Nat
  | .basic _ => 1
  | .seq a b => longest a + longest b
  | .ifz _ a b => max (1 + longest a) (1 + longest b + 1)
  | _ => 0

private def acyclic : Stmt → Bool
  | .basic _ | .asm [] => true
  | .seq a b | .ifz _ a b => acyclic a && acyclic b
  | _ => false

private theorem bounded {p s u c} (ev : Eval p s u c) (h : acyclic p) :
    c.get .instr ≤ longest p := by
  induction ev with
  | @basic b => cases b <;> exact Nat.le_refl 1
  | seq _ _ ha hb =>
    simp only [acyclic,Bool.and_eq_true] at h
    exact Nat.add_le_add (ha h.1) (hb h.2)
  | ifz_z _ _ ih =>
    simp only [acyclic,Bool.and_eq_true] at h
    exact Nat.le_trans (Nat.add_le_add_left (ih h.1) 1) (Nat.le_max_left _ _)
  | ifz_nz _ _ ih =>
    simp only [acyclic,Bool.and_eq_true] at h
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (ih h.2) 1) 1) (Nat.le_max_right _ _)
  | w_z | w_nz => contradiction
  | @asm d s u c path =>
    cases d with
    | cons => contradiction
    | nil =>
      have e : c = 0 := (Steps.det (fetch_end []) path .refl).2
      rw [e]; exact Nat.le_refl 0

/-- Per-call Form instruction budget, not elapsed cycles or boundary work. -/
def budget (s : MSt) : Action n → Nat
  | .dispatch => (BootDispatch.price BootDispatch.selected (decide (s.mem (s.regs 1) = 0))).get .instr
  | .invoke => 19 * min (s.regs 2) (s.regs 3) + 12
  | .reset => (KScrub.scrubCost (s.regs 1)).get .instr
  | .account .. => 54

theorem metered {s u c} {a : Action n} (v : Valid s.mem) (en : enabled s a)
    (run : Run (program cap) s a u c) : effect cap a s u c ∧ Valid u.mem ∧
    c.get .instr ≤ budget s a := by
  obtain ⟨post,ok⟩ := (implements cap).refines (s := s) (a := a) v en run
  change effect cap a s u c at post
  refine ⟨post,ok,?_⟩
  cases a with
  | dispatch => rw [post.2]; exact Nat.le_refl _
  | reset => rw [post.2.2]; exact Nat.le_refl _
  | invoke =>
    exact Nat.le_trans post.instructions
      (Nat.add_le_add_right (Nat.mul_le_mul_left 19 post.loads) 12)
  | account i op =>
    obtain ⟨t,k,ev,_⟩ := transition_spec (index cap i) false op s
    have e : k = c := (Steps.det (fetch_end _) (sys_correct _ ev) run).2
    rw [← e]
    apply Nat.le_trans (bounded ev ?_)
    · change longest _ ≤ 54
      cbv
    · cbv

def pairedAction : PairedProcedures.Role → Action 2
  | .dispatch => .dispatch
  | .invoke => .invoke
  | .reset => .reset
  | .account b op => .account (if b then 1 else 0) op

theorem paired_source (r : PairedProcedures.Role) :
    program (by decide) (pairedAction r) = PairedProcedures.source r := by
  cases r with
  | account b op => simp only [pairedAction,program,paired,PairedProcedures.source]
  | _ => rfl

/-- Coverage in the reverse direction prevents adding an unbound action. -/
theorem covered (a : Action 2) : ∃ r ∈ PairedProcedures.roles, pairedAction r = a := by
  cases a with
  | dispatch => exact ⟨.dispatch,PairedProcedures.complete _,rfl⟩
  | invoke => exact ⟨.invoke,PairedProcedures.complete _,rfl⟩
  | reset => exact ⟨.reset,PairedProcedures.complete _,rfl⟩
  | account i op =>
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · exact ⟨.account false op,PairedProcedures.complete _,rfl⟩
    · exact ⟨.account true op,PairedProcedures.complete _,rfl⟩

def Bound (b : ByteArray) (a : Action 2) : Prop :=
  ∃ r ∈ PairedProcedures.roles, pairedAction r = a ∧
    compile (gen (program (by decide) a)) = PairedProcedures.code r ∧
    ∃ text, PairedProcedures.emit r = .ok text ∧ text.size ≠ 0 ∧
      b.extract (PairedProcedures.offset r) (PairedProcedures.offset r + text.size) = text

theorem linked {b : ByteArray} (ok : PairedImage.accept b) (a : Action 2) : Bound b a := by
  obtain ⟨r,mem,rfl⟩ := covered a
  exact ⟨r,mem,rfl,by rw [paired_source]; rfl,(PairedImage.registered ok r).1⟩

end FormLang.Architecture.ServiceKernel
