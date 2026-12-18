import FormLang.Sys.Exec
import FormLang.Sys.TenantTable

/-!
Fixed-slot invocation admission. Specialize `transition` to a target tenant,
slot and operation. The kernel authenticates the caller via Kernel.CUR, not
an argument. r0 = expected epoch, r1 = positive reservation (repeat on
both dispatch and finish), r16 = success bit. Scratch r16..19 is private.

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

-- Each block ends in one saturating difference in r16. Branch immediately
-- so both directions of equality can share r17/r18 without summing or spilling.
private def checks (t : Tenant) (b : Bool) (op : Op) : List (List Basic) :=
  let p := slot t b
  let old := if op = .reserve then 18 else 1
  [ [.li 17 CUR, .ld 17 17, .li 18 (rec t.val), .sub 16 17 18],
    [.sub 16 18 17],
    [.li 17 p, .ld 17 17, .li 18 op.before, .sub 16 17 18],
    [.sub 16 18 17],
    [.li 17 (p+1), .ld 17 17, .sub 16 17 0],
    [.sub 16 0 17],
    [.li 18 (maxWord - 1), .sub 16 0 18],
    [.li 18 1, .sub 16 18 1],
    [.li 17 (p+2), .ld 17 17, .li 18 0, .sub 16 17 old],
    [.sub 16 old 17],
    [.li 17 (row t), .ld 17 17, .li 18 maxWord, .sub 16 17 18],
    [.li 18 (slot t (!b) + 2), .ld 18 18, .sub 19 17 18, .sub 16 1 19] ]

private def writeSlot (p : Nat) (op : Op) : Stmt :=
  chain [ .li 17 p, .li 16 op.after, .st 17 16,
    .li 17 (p+1), .li 18 (if op = .finish then 1 else 0),
    .add 16 0 18, .st 17 16,
    .li 17 (p+2), .li 18 0, .st 17 (if op = .finish then 18 else 1), .li 16 1 ]

private def guards : List (List Basic) → Stmt → Stmt
  | [], k => k
  | x :: xs, k => .seq (chain x) (.ifz 16 (guards xs k) (.basic (.li 16 0)))

/-- Statement model for the specialized Form template. The result is in r16. -/
def transition (t : Tenant) (b : Bool) (op : Op) : Stmt :=
  guards (checks t b op) (writeSlot (slot t b) op)

private def Pass : List (List Basic) → MSt → Prop
  | [], _ => True
  | x :: xs, s => let v := srun (chain x) s; v.regs 16 = 0 ∧ Pass xs v

private def Clean : List (List Basic) → Prop
  | [] => True
  | x :: xs => (∀ s, (srun (chain x) s).mem = s.mem) ∧ Clean xs

private theorem guarded (xs : List (List Basic)) (s : MSt) (k : Stmt)
    (hk : Straight k = true) (hc : Clean xs) :
    ∃ u c, Eval (guards xs k) s u c ∧
      ((Pass xs s ∧ u = srun k (xs.foldl (fun v x => srun (chain x) v) s)) ∨
       (¬ Pass xs s ∧ u.regs 16 = 0 ∧ u.mem = s.mem)) := by
  induction xs generalizing s with
  | nil => exact ⟨_, _, straight_eval k hk s, .inl ⟨trivial, rfl⟩⟩
  | cons x xs ih =>
    let v := srun (chain x) s
    have hx : Straight (chain x) = true := by
      clear v hc
      induction x with
      | nil => rfl
      | cons a l h => simp [chain, Straight, h]
    have e := straight_eval _ hx s
    have hm : v.mem = s.mem := hc.1 s
    by_cases h : v.regs 16 = 0
    · obtain ⟨u,c,ev,p⟩ := ih v hc.2
      refine ⟨_, _, .seq e (.ifz_z h ev), ?_⟩
      rcases p with ⟨ok,rfl⟩ | ⟨no,hz,he⟩
      · exact .inl ⟨⟨h,ok⟩,rfl⟩
      · exact .inr ⟨fun a => no a.2,hz,he.trans hm⟩
    · exact ⟨_, _, .seq e (.ifz_nz h .basic), .inr ⟨fun a => h a.1, rfl, hm⟩⟩

-- Check two consecutive branches together. The remaining tests see the same
-- inputs, even though the comparisons change the scratch registers.
private theorem pass_pair {x y : List Basic} {xs : List (List Basic)} {P Q : MSt → Prop}
    (step : ∀ s, let u := srun (chain x) s; let v := srun (chain y) u
      ((u.regs 16 = 0 ∧ v.regs 16 = 0) ↔ P s) ∧ (Q v ↔ Q s))
    (tail : ∀ s, Pass xs s ↔ Q s) :
    ∀ s, Pass (x :: y :: xs) s ↔ P s ∧ Q s := by
  intro s
  rw [Pass, Pass, ← and_assoc]
  exact and_congr (step s).1 ((tail _).trans (step s).2)

private theorem both_zero (a b : Nat) : a - b = 0 ∧ b - a = 0 ↔ a = b := by
  rw [Nat.sub_eq_zero_iff_le, Nat.sub_eq_zero_iff_le, ← Nat.le_antisymm_iff]

private theorem sub_test (a b : Nat) (s : MSt) :
    (execB (.sub 16 a b) s).regs 16 = 0 ↔ s.regs a ≤ s.regs b := Nat.sub_eq_zero_iff_le

private theorem check_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    Pass (checks t b op) s ↔ Allowed t b op s := by
  let p := slot t b
  have tests : ∀ v : MSt, Pass (checks t b op) v ↔
      v.mem CUR = rec t.val ∧ v.mem p = op.before ∧ v.mem (p+1) = v.regs 0 ∧
      (v.regs 0 ≤ maxWord - 1 ∧ 1 ≤ v.regs 1) ∧
      v.mem (p+2) = (if op = .reserve then 0 else v.regs 1) ∧
      (v.mem (row t) ≤ maxWord ∧ v.regs 1 ≤ v.mem (row t) - v.mem (slot t (!b) + 2)) ∧ True := by
    unfold checks
    repeat' apply pass_pair
    all_goals intro v; first | exact Iff.rfl | refine ⟨?_, Iff.rfl⟩
    · exact both_zero (v.mem CUR) (rec t.val)
    · exact both_zero (v.mem p) op.before
    · exact both_zero (v.mem (p+1)) (v.regs 0)
    · let u := srun (chain [.li 18 (maxWord - 1), .sub 16 0 18]) v
      exact and_congr (sub_test 0 18 (execB (.li 18 (maxWord - 1)) v))
        (sub_test 18 1 (execB (.li 18 1) u))
    · cases op <;> exact both_zero (v.mem (p+2)) _
    · let u := srun (chain [.li 17 (row t), .ld 17 17, .li 18 maxWord]) v
      let w := srun (chain [.sub 16 17 18, .li 18 (slot t (!b) + 2), .ld 18 18, .sub 19 17 18]) u
      exact and_congr (sub_test 17 18 u) (sub_test 1 19 w)
  rw [tests]
  constructor
  · rintro ⟨i,a,e,⟨h,n⟩,c,⟨m,q⟩,_⟩
    -- A positive request fitting the remainder rules out truncated subtraction.
    have fit := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le n q)
    exact ⟨i, a, e, Nat.add_le_of_le_sub (by decide : 1 ≤ maxWord) h, n, m,
      Nat.add_le_of_le_sub (Nat.le_of_lt fit) q, c⟩
  · rintro ⟨i,a,e,h,n,m,q,c⟩
    exact ⟨i, a, e, ⟨Nat.le_sub_of_add_le h, n⟩, c, ⟨m, Nat.le_sub_of_add_le q⟩, trivial⟩

private theorem write_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    let ready := (checks t b op).foldl (fun v x => srun (chain x) v) s
    let u := srun (writeSlot (slot t b) op) ready
    u.regs 16 = 1 ∧ u.mem = commit t b op s := by
  cases op <;> exact ⟨rfl, rfl⟩

def Result (t : Tenant) (b : Bool) (op : Op) (s u : MSt) : Prop :=
  (Allowed t b op s ∧ u.regs 16 = 1 ∧ u.mem = commit t b op s) ∨
  (¬ Allowed t b op s ∧ u.regs 16 = 0 ∧ u.mem = s.mem)

/-- Total, including malformed inputs. No invariant needed for exact rejection. -/
theorem transition_spec (t : Tenant) (b : Bool) (op : Op) (s : MSt) :
    ∃ u c, Eval (transition t b op) s u c ∧ Result t b op s u := by
  have clean : Clean (checks t b op) := by
    simp only [checks, Clean]
    repeat' first | exact True.intro | refine ⟨fun _ => rfl, ?_⟩
  obtain ⟨u,c,e,h⟩ := guarded _ s (writeSlot (slot t b) op) rfl clean
  refine ⟨u, c, e, ?_⟩
  rw [check_spec] at h
  rcases h with ⟨ha,rfl⟩ | hn
  · exact .inl ⟨ha, write_spec t b op s⟩
  · exact .inr hn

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

private theorem Frame.peer {t : Tenant} {b : Bool} {m n : Mem} (f : Frame t b m n)
    (i : Nat) (hi : i ≤ 2) : n (slot t (!b) + i) = m (slot t (!b) + i) := by
  apply f
  cases b <;> simp only [Bool.not_true, Bool.not_false]
  · exact .inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ i))
  · exact .inl (Nat.lt_succ_of_le (Nat.add_le_add_left hi _))

private theorem Frame.other_slot {t v : Tenant} {b : Bool} {m n : Mem} (f : Frame t b m n)
    (hv : v ≠ t) (d : Bool) (i : Nat) (hi : i ≤ 2) : n (slot v d + i) = m (slot v d + i) := by
  rw [slot, Nat.add_assoc]
  exact f.other v hv _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) (by split <;> decide))

private theorem Op.valid_after (op : Op) {epoch n : Nat} (he : epoch < maxWord) (hn : 0 < n) :
    let e := epoch + (if op = .finish then 1 else 0)
    let charge := if op = .finish then 0 else n
    op.after ≤ 2 ∧ (op.after = 0 ↔ charge = 0) ∧ e ≤ maxWord ∧ (op.after ≠ 0 → e < maxWord) := by
  have busy (p : Nat) (hp : p ≠ 0) : p = 0 ↔ n = 0 := iff_of_false hp (Nat.ne_of_gt hn)
  cases op
  · exact ⟨by decide, busy 1 (by decide), Nat.le_of_lt he, fun _ => he⟩
  · exact ⟨Nat.le_refl 2, busy 2 (by decide), Nat.le_of_lt he, fun _ => he⟩
  · exact ⟨Nat.zero_le _, Iff.rfl, he, fun h => absurd rfl h⟩

private theorem committed {t : Tenant} {b : Bool} {op : Op} {s : MSt}
    (ha : Allowed t b op s) (hv : Valid s.mem) : Valid (commit t b op s) := by
  intro v
  have f := commit_frame t b op s
  by_cases eq : v = t
  · subst v
    obtain ⟨_,_,_,he,hn,hc,hb,_⟩ := ha
    have peer := (hv t).2.2 (!b)
    have cap := f (row t) (.inl (layout t b).2.2.1)
    have target : commit t b op s (slot t b) = op.after ∧
        commit t b op s (slot t b + 1) = s.regs 0 + (if op = .finish then 1 else 0) ∧
        commit t b op s (slot t b + 2) = (if op = .finish then 0 else s.regs 1) := by
      simp [commit, upd]
    rw [cap]
    refine ⟨hc, ?_, fun d => ?_⟩
    · have charge : commit t b op s (slot t b + 2) ≤ s.regs 1 := by
        rw [target.2.2]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      have sum := Nat.le_trans (Nat.add_le_add charge (Nat.le_of_eq (f.peer 2 (by decide)))) hb
      cases b <;> simp only [Bool.not_true, Bool.not_false] at sum
      · exact sum
      · rw [Nat.add_comm]
        exact sum
    · by_cases hd : d = b
      · subst d
        dsimp only
        rw [target.1, target.2.1, target.2.2]
        exact op.valid_after he hn
      · have hd' := Bool.eq_not_of_ne hd
        subst d
        have base := f.peer 0 (by decide)
        simp only [Nat.add_zero] at base
        simpa only [base, f.peer 1 (by decide), f.peer 2 (by decide)] using peer
  · have base (d : Bool) := f.other_slot eq d 0 (by decide)
    simp only [Nat.add_zero] at base
    have cap := f.other v eq 0 (by decide)
    simp only [Nat.add_zero] at cap
    simpa only [base, f.other_slot eq _ 1 (by decide), f.other_slot eq _ 2 (by decide), cap] using hv v

/-- Every terminating compiled execution agrees with the exact decision.
Both branches preserve the aggregate reservation invariant and isolation. -/
theorem machine_safe {t : Tenant} {b : Bool} {op : Op} {s u : MSt} {c : Cost Res}
    (hv : Valid s.mem)
    (run : Steps (compile (transition t b op)) 0 s
      (compile (transition t b op)).length u c) :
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
    (e : Eval (transition t b op) s u c)
    (bad : s.mem CUR ≠ rec t.val ∨ s.regs 0 ≠ s.mem (slot t b + 1) ∨
      maxWord ≤ s.regs 0 ∨ s.mem (row t) < s.regs 1 + s.mem (slot t (!b) + 2)) :
    u.regs 16 = 0 ∧ u.mem = s.mem := by
  obtain ⟨v,_,ev,h⟩ := transition_spec t b op s
  obtain rfl := (Eval.det e ev).1
  rcases h with ⟨ha,_,_⟩ | ⟨_,ok⟩
  · obtain ⟨ho,_,he,hl,_,_,hc,_⟩ := ha
    rcases bad with h | h | h | h
    · exact absurd ho h
    · exact absurd he.symm h
    · exact absurd h (Nat.not_le_of_gt hl)
    · exact absurd h (Nat.not_lt_of_ge hc)
  · exact ok

end FormLang.Sys.KAdmission
