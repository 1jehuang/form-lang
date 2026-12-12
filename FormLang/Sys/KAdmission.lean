import FormLang.Sys.Kernel

/-!
Fixed-slot invocation admission. Specialize `transition` to a target tenant,
slot and operation. The kernel authenticates the caller via Kernel.CUR, not
an argument. r0 = expected epoch, r1 = positive reservation (repeat on
both dispatch and finish), r16 = success bit. Scratch r16..46 is private.

Reserve a separate seven-word row per tenant after 65536 Kernel records:
immutable capacity, then two (phase, epoch, charge) triples. Start with zero
triples and capacities at most maxWord. Free -> queued -> running -> free.
Finish releases the reservation and advances the epoch. At maxWord a free
slot retires permanently. No summing untrusted amounts in the program.

Scope: sequential Sys (Nat words, saturating subtraction), protected CUR and
rows, stable tenant identities, serialized whole calls. No native wrapping
subtraction semantics, concurrency, crash recovery, tenant code execution,
physical resource metering, global capacity provisioning or liveness claim.
Dispatch is permission/state change only. Do not expose scratch to guests.
-/
namespace FormLang.Sys.KAdmission
open Isa Sys Kernel

abbrev Tenant := Fin 65536
abbrev Mem := Nat → Nat
def maxWord : Nat := 18446744073709551615
def row (t : Tenant) := rec 65536 + 7 * t.val
def slot (t : Tenant) (b : Bool) := row t + (if b then 4 else 1)

theorem layout (t : Tenant) (b : Bool) :
    CUR < rec t.val ∧ rec t.val + 4 ≤ row t ∧ row t < slot t b ∧
    slot t b + 2 < row t + 7 ∧ row t + 7 ≤ maxWord := by
  unfold slot row rec TT CUR maxWord
  split <;> omega

inductive Op where | reserve | dispatch | finish
  deriving DecidableEq

def Op.before : Op → Nat | .reserve => 0 | .dispatch => 1 | .finish => 2
def Op.after : Op → Nat | .reserve => 1 | .dispatch => 2 | .finish => 0

def Allowed (t : Tenant) (b : Bool) (op : Op) (s : MSt) : Prop :=
  let p := slot t b
  s.mem CUR = rec t.val ∧ s.mem p = op.before ∧
  s.mem (p+1) = s.regs 0 ∧ s.regs 0 < maxWord ∧
  0 < s.regs 1 ∧ s.mem (row t) ≤ maxWord ∧
  s.regs 1 + s.mem (slot t (!b) + 2) ≤ s.mem (row t) ∧
  s.mem (p+2) = (if op = .reserve then 0 else s.regs 1)

/-- The only runtime addition (epoch increment) fits even on the final
finish. The aggregate fits too, though the code never evaluates that sum. -/
theorem Allowed.bounds {t : Tenant} {b : Bool} {op : Op} {s : MSt}
    (h : Allowed t b op s) :
    s.regs 0 + 1 ≤ maxWord ∧ s.regs 1 + s.mem (slot t (!b) + 2) ≤ maxWord := by
  obtain ⟨_,_,_,he,_,hc,hb,_⟩ := h
  exact ⟨he, Nat.le_trans hb hc⟩

def commit (t : Tenant) (b : Bool) (op : Op) (s : MSt) : Mem :=
  let p := slot t b
  upd (upd (upd s.mem p op.after) (p+1)
    (s.regs 0 + (if op = .finish then 1 else 0))) (p+2)
    (if op = .finish then 0 else s.regs 1)

private def chain : List Basic → Stmt
  | [] => .skip
  | x :: xs => .seq (.basic x) (chain xs)

-- r19/21/23 retain the only store destinations. Each comparison gets
-- its own guard: even summing the differences could overflow a word.
private def checks (t : Tenant) (b : Bool) (op : Op) : Stmt :=
  let old := if op = .reserve then 32 else 1
  chain [ .li 16 (rec t.val), .li 17 CUR, .ld 18 17,
    .li 19 (slot t b), .ld 20 19, .li 21 (slot t b + 1), .ld 22 21,
    .li 23 (slot t b + 2), .ld 24 23, .li 25 (slot t (!b) + 2), .ld 26 25,
    .li 27 (row t), .ld 28 27, .li 29 op.before, .li 30 (maxWord - 1),
    .li 31 1, .li 32 0, .sub 33 16 18, .sub 34 18 16,
    .sub 35 20 29, .sub 36 29 20, .sub 37 22 0, .sub 38 0 22,
    .sub 39 0 30, .sub 40 31 1, .sub 41 24 old, .sub 42 old 24,
    .sub 43 28 26, .sub 44 1 43, .li 45 maxWord, .sub 46 28 45 ]

private def writeSlot (op : Op) : Stmt :=
  chain [ .li 16 op.after, .st 19 16, .li 17 (if op = .finish then 1 else 0),
    .add 18 0 17, .st 21 18, .st 23 (if op = .finish then 32 else 1), .li 16 1 ]

private def guards : List Nat → Stmt → Stmt
  | [], k => k
  | r :: rs, k => .ifz r (guards rs k) (.basic (.li 16 0))

private def tests := [33,34,35,36,37,38,39,40,41,42,44,46]

/-- Standalone entry point with fixed ABI. -/
def transition (t : Tenant) (b : Bool) (op : Op) : Sys Exp := do
  emit (.seq (checks t b op) (guards tests (writeSlot op)))
  return arg 16

private def Pass (s : MSt) : List Nat → Prop
  | [] => True
  | r :: rs => s.regs r = 0 ∧ Pass s rs

private theorem guarded (rs : List Nat) (s : MSt) (k : Stmt) (hk : Straight k = true) :
    ∃ u c, Eval (guards rs k) s u c ∧
      ((Pass s rs ∧ u = srun k s) ∨ (¬ Pass s rs ∧ u.regs 16 = 0 ∧ u.mem = s.mem)) := by
  induction rs with
  | nil => exact ⟨_, _, straight_eval k hk s, .inl ⟨trivial, rfl⟩⟩
  | cons r rs ih =>
    by_cases h : s.regs r = 0
    · obtain ⟨u,c,e,p⟩ := ih
      exact ⟨_, _, .ifz_z h e, by simpa [Pass, h] using p⟩
    · exact ⟨_, _, .ifz_nz h .basic, .inr ⟨fun a => h a.1, rfl, rfl⟩⟩

private def ready (t : Tenant) (b : Bool) (op : Op) (s : MSt) :=
  srun (checks t b op) s

private theorem check_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    Pass (ready t b op s) tests ↔ Allowed t b op s := by
  by_cases h : op = .reserve <;>
    simp [tests, Pass, ready, checks, h, chain, srun, execB, upd, Allowed, maxWord, Nat.sub_eq_zero_iff_le] <;> omega

private theorem write_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    let u := srun (writeSlot op) (ready t b op s)
    u.regs 16 = 1 ∧ u.mem = commit t b op s := by
  by_cases h : op = .finish <;>
    simp [writeSlot, ready, checks, h, chain, srun, execB, upd, commit]

def Result (t : Tenant) (b : Bool) (op : Op) (s u : MSt) : Prop :=
  (Allowed t b op s ∧ u.regs 16 = 1 ∧ u.mem = commit t b op s) ∨
  (¬ Allowed t b op s ∧ u.regs 16 = 0 ∧ u.mem = s.mem)

/-- Total, including malformed inputs. No invariant needed for exact rejection. -/
theorem transition_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    ∃ u c, Eval (gen (transition t b op)) s u c ∧ Result t b op s u := by
  obtain ⟨u,c,e,h⟩ := guarded tests (ready t b op s) (writeSlot op) rfl
  have init : Eval (checks t b op) s (ready t b op s) _ := straight_eval _ rfl s
  refine ⟨u, _, .seq init e, ?_⟩
  rw [check_spec] at h
  rcases h with ⟨ha,rfl⟩ | ⟨hn,hz,hm⟩
  · exact .inl ⟨ha, write_spec t b op s⟩
  · exact .inr ⟨hn,hz,hm.trans (by simp [ready, checks, chain, srun, execB])⟩

/-- Both queued and running jobs consume the tenant's protected capacity. -/
def Valid (m : Mem) : Prop := ∀ t : Tenant,
  m (row t) ≤ maxWord ∧
  m (slot t false + 2) + m (slot t true + 2) ≤ m (row t) ∧
  ∀ b : Bool, let p := slot t b
    m p ≤ 2 ∧ (m p = 0 ↔ m (p+2) = 0) ∧ m (p+1) ≤ maxWord ∧
      (m p ≠ 0 → m (p+1) < maxWord)

theorem valid_empty (m : Mem) (cap : ∀ t, m (row t) ≤ maxWord)
    (empty : ∀ t b, m (slot t b) = 0 ∧ m (slot t b + 1) = 0 ∧ m (slot t b + 2) = 0) :
    Valid m := by
  intro t
  refine ⟨cap t, ?_, fun b => ?_⟩
  · simp [(empty t false).2.2, (empty t true).2.2]
  · simp [(empty t b).1, (empty t b).2.1, (empty t b).2.2]

/-- No writes anywhere except the three selected words. -/
def Frame (t : Tenant) (b : Bool) (m n : Mem) : Prop :=
  ∀ j, (j < slot t b ∨ slot t b + 2 < j) → n j = m j

theorem Frame.other {t : Tenant} {b : Bool} {m n : Mem} (h : Frame t b m n)
    (v : Tenant) (hv : v ≠ t) (i : Nat) (hi : i < 7) : n (row v + i) = m (row v + i) := by
  apply h
  have ne : v.val ≠ t.val := fun e => hv (Fin.ext e)
  unfold slot row
  split <;> omega

private theorem commit_frame (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    Frame t b s.mem (commit t b op s) := by
  intro j hj
  simp [commit, upd, show j ≠ slot t b + 2 by omega, show j ≠ slot t b + 1 by omega,
    show j ≠ slot t b by omega]

private theorem committed {t : Tenant} {b : Bool} {op : Op} {s : MSt}
    (ha : Allowed t b op s) (hv : Valid s.mem) : Valid (commit t b op s) := by
  intro v
  have f := commit_frame t b op s
  by_cases eq : v = t
  · subst v
    obtain ⟨_,_,_,he,hn,hc,hb,_⟩ := ha
    have peer := (hv t).2.2 (!b)
    have cap := f (row t) (.inl (layout t b).2.2.1)
    have other (i : Nat) (hi : i ≤ 2) :
        commit t b op s (slot t (!b) + i) = s.mem (slot t (!b) + i) := by
      apply f
      cases b <;> simp [slot] <;> omega
    have target : commit t b op s (slot t b) = op.after ∧
        commit t b op s (slot t b + 1) = s.regs 0 + (if op = .finish then 1 else 0) ∧
        commit t b op s (slot t b + 2) = (if op = .finish then 0 else s.regs 1) := by
      simp [commit, upd]
    rw [cap]
    refine ⟨hc, ?_, fun d => ?_⟩
    · have ho := other 2 (by decide)
      have ht := target.2.2
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hb ho <;>
        split at ht <;> omega
    · by_cases hd : d = b
      · subst d
        dsimp only
        rw [target.1, target.2.1, target.2.2]
        cases op <;> simp [Op.after] <;> omega
      · have hd' : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
        subst d
        have base := other 0 (by decide)
        simp only [Nat.add_zero] at base
        simpa only [base, other 1 (by decide),
          other 2 (by decide)] using peer
  · have off (d : Bool) (i : Nat) (hi : i ≤ 2) :
        commit t b op s (slot v d + i) = s.mem (slot v d + i) := by
      unfold slot
      rw [Nat.add_assoc]
      exact f.other v eq _ (by split <;> omega)
    have base (d : Bool) := off d 0 (by decide)
    simp only [Nat.add_zero] at base
    have cap := f.other v eq 0 (by decide)
    simp only [Nat.add_zero] at cap
    simpa only [base, off _ 1 (by decide), off _ 2 (by decide), cap] using hv v

/-- Every terminating compiled execution agrees with the exact decision.
Both branches preserve the aggregate reservation invariant and isolation. -/
theorem machine_safe {t : Tenant} {b : Bool} {op : Op} {s u : MSt} {c : Cost Res}
    (hv : Valid s.mem)
    (run : Steps (compile (gen (transition t b op))) 0 s
      (compile (gen (transition t b op))).length u c) :
    Result t b op s u ∧ Valid u.mem ∧ Frame t b s.mem u.mem := by
  obtain ⟨v,_,e,h⟩ := transition_spec t b op s
  obtain rfl := (machine_eq_source e run).1
  refine ⟨h, ?_⟩
  rcases h with ⟨ha,_,hm⟩ | ⟨_,_,hm⟩
  · rw [hm]
    exact ⟨committed ha hv, commit_frame t b op s⟩
  · rw [hm]
    exact ⟨hv, fun _ _ => rfl⟩

/-- Even without a valid table, bad identity, epoch or quota cannot cause
stores. The sum here is mathematical, not an instruction in the program. -/
theorem reject {t : Tenant} {b : Bool} {op : Op} {s u : MSt} {c : Cost Res}
    (e : Eval (gen (transition t b op)) s u c)
    (bad : s.mem CUR ≠ rec t.val ∨ s.regs 0 ≠ s.mem (slot t b + 1) ∨
      maxWord ≤ s.regs 0 ∨ s.mem (row t) < s.regs 1 + s.mem (slot t (!b) + 2)) :
    u.regs 16 = 0 ∧ u.mem = s.mem := by
  obtain ⟨v,_,ev,h⟩ := transition_spec t b op s
  obtain rfl := (Eval.det e ev).1
  rcases h with ⟨ha,_,_⟩ | ⟨_,ok⟩
  · obtain ⟨ho,_,he,hl,_,_,hc,_⟩ := ha
    omega
  · exact ok

end FormLang.Sys.KAdmission
