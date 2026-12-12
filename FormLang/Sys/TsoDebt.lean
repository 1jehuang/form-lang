import FormLang.Sys.TsoIpi

/-!
# IPI debt, rust-kernel 5f8feb9a, crates/hal/src/ipi_quota.rs

Manual retirement correspondence, not compiler verification. Inherit TsoIpi's
bucket hypotheses. One fixed configuration from clean counters/debts, no
u64 wrap. Words 2,3 are CHARGED, THROTTLED, then 256 DEBT words. Project
fetch_add (even Relaxed) as lock xadd, fetch_sub as its atomic before/after
**effect** (successful CAS on the current value since Tso has unsigned Nat
xadd only). Neither a retry nor a literal CAS instruction is required on
hardware. Assume stable distinct CPU slots and one non-reentrant payer per
slot: a positive Acquire guard remains positive through fetch_sub. In
particular concurrent payers on one clamped slot would be unsound.

`Run` overapproximates branch selection: loads, failed retries, wait and
other preserving steps may interleave freely. On try_take false even a
stale zero is allowed. Pending calls pooled by phase (not identity), like
Ipi.History's unspent credits. Assume faithful site annotations, no other
writers. Charges count invocations, not LAPIC delivery: user_only || root != 0
in tlb::send_ipi, cpu < online() in percpu::send_resched_ipi_charged.
ipi_stats' two separate reads need not form a snapshot.
-/
namespace FormLang.Sys.Tso.Ipi.Debt
open Isa

def slot (cpu : Nat) := min cpu 255

def total (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total m n + m (4+n)

private theorem below (m : Nat → Nat) (a v n : Nat) (h : a < 4 ∨ 4+n ≤ a) :
    total (upd m a v) n = total m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (by omega)]
    simp [upd, show 4+n ≠ a by omega]

private theorem replace (m : Nat → Nat) (i v n : Nat) (h : i < n) :
    total (upd m (4+i) v) n + m (4+i) = total m n + v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total, total]
    by_cases e : i = n
    · subst i
      rw [below _ _ _ _ (by omega)]
      simp [upd, Nat.add_right_comm]
    · have := ih (by omega)
      rw [show upd m (4+i) v (4+n) = m (4+n) by simp [upd, Ne.symm e]]
      omega

/-- Increment retirement with r1 addressing the atomic and r3 holding one. -/
def Inc (c d : Cfg) (a : Nat) : Prop :=
  ∃ i, ∃ h : i < c.ths.length, ∃ p r b t,
    c.ths[i] = ⟨.xadd 4 1 3 :: p, r, b⟩ ∧ r 1 = a ∧ r 3 = 1 ∧
    exec1 (.xadd 4 1 3) r b c.mem = some (t, [], d.mem) ∧ d.ths = c.ths.set i ⟨p,t,[]⟩

theorem inc_step {c d a} (h : Inc c d a) : Step c d ∧ d.mem = upd c.mem a (c.mem a + 1) := by
  obtain ⟨i, hi, p, r, b, t, ht, rfl, hr, hx, hd⟩ := h
  refine ⟨⟨i, hi, ⟨p,t,[]⟩, d.mem, by rw [ht]; exact .exec hx, by rw [← hd]⟩, ?_⟩
  cases b <;> simp [exec1, hr] at hx
  exact hx.2.symm

/-- g,u,z,n as in History. a = charged but not yet classified, w =
    throttled awaiting debt increment, r = payment grants awaiting decrement,
    f = completed decrements. Successful direct takes finish a charge. -/
inductive Run (s b cap p hi : Nat) : Cfg → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | init {c : Cfg} : c.mem 0 = b → c.mem 1 = s → c.mem 2 = 0 → c.mem 3 = 0 →
      total c.mem 256 = 0 → Run s b cap p hi c 0 0 0 0 0 0 0 0
  | other {c d g u z n a w r f} : Run s b cap p hi c g u z n a w r f → Step c d →
      (∀ j, j < 260 → d.mem j = c.mem j) → Run s b cap p hi d g u z n a w r f
  | claim {c d g u z n a w r f l now k o} : Run s b cap p hi c g u z n a w r f →
      now ≤ hi → k = mint l now p → 0 < k → Cas c d 0 l (l+k*p) o →
      Run s b cap p hi d g (u + if o = l then k else 0) z (n + if o = l then k else 0) a w r f
  | credit {c d g u z n a w r f t k o} : Run s b cap p hi c g u z n a w r f →
      k ≤ u → Cas c d 1 t (min cap (t+k)) o →
      Run s b cap p hi d g (u - if o = t then k else 0) (z + if o = t then t+k-cap else 0) n a w r f
  | charge {c d g u z n a w r f} : Run s b cap p hi c g u z n a w r f → Inc c d 2 →
      Run s b cap p hi d g u z n (a+1) w r f
  | direct {c d g u z n a w r f t} : Run s b cap p hi c g u z n (a+1) w r f →
      0 < t → Cas c d 1 t (t-1) t → Run s b cap p hi d (g+1) u z n a w r f
  | throttle {c d g u z n a w r f} : Run s b cap p hi c g u z n (a+1) w r f → Inc c d 3 →
      Run s b cap p hi d g u z n a (w+1) r f
  | book {c d g u z n a w r f cpu} : Run s b cap p hi c g u z n a (w+1) r f →
      Inc c d (4+slot cpu) → Run s b cap p hi d g u z n a w r f
  | reserve {c d g u z n a w r f t} : Run s b cap p hi c g u z n a w r f →
      0 < t → Cas c d 1 t (t-1) t → Run s b cap p hi d (g+1) u z n a w (r+1) f
  | pay {c d g u z n a w r f cpu v} : Run s b cap p hi c g u z n a w (r+1) f →
      Cas c d (4+slot cpu) (v+1) v (v+1) → Run s b cap p hi d g u z n a w r (f+1)

variable {s b cap p hi g u z n a w r f : Nat} {c : Cfg}

private theorem preserve {d : Cfg} {j v} (hj : 2 ≤ j) (he : Step c d)
    (hm : d.mem = upd c.mem j v) (h : History s b cap p hi c g u z n) :
    History s b cap p hi d g u z n := by
  apply History.other h he <;> simp [hm, upd, show 0 ≠ j by omega, show 1 ≠ j by omega]

theorem project (h : Run s b cap p hi c g u z n a w r f) : History s b cap p hi c g u z n := by
  induction h with
  | init l t => exact .init l t
  | other _ e m ih => exact .other ih e (m 0 (by decide)) (m 1 (by decide))
  | claim _ h k pos e ih => exact .claim ih h k pos e
  | credit _ h e ih => exact .credit ih h e
  | direct _ pos e ih | reserve _ pos e ih => simpa using History.take ih pos e
  | charge _ e ih | throttle _ e ih | book _ e ih =>
    exact preserve (by omega) (inc_step e).1 (inc_step e).2 ih
  | pay _ e ih =>
    obtain ⟨hs, _, hm⟩ := cas_step e
    rw [ite_eq_left rfl] at hm
    exact preserve (by omega) hs hm ih

private theorem total_eq {m m' : Nat → Nat} (h : ∀ j, j < 260 → m' j = m j)
    (k : Nat) (hk : k ≤ 256) : total m' k = total m k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, total, ih (by omega), h _ (by omega)]

set_option maxHeartbeats 1500000 in
theorem accounting (h : Run s b cap p hi c g u z n a w r f) :
    c.mem 2 + r = g + total c.mem 256 + a + w ∧ c.mem 3 = total c.mem 256 + f + w := by
  induction h with
  | init _ _ hc ht hz => rw [hc, ht, hz]; decide
  | other _ _ hm ih => rwa [total_eq hm 256 (by decide), hm 2 (by decide), hm 3 (by decide)]
  | claim _ _ _ _ e ih | credit _ _ e ih | direct _ _ e ih | reserve _ _ e ih =>
    rw [(cas_step e).2.2]; split <;>
      (try rw [below _ _ _ 256 (by left; decide)]) <;> (try simp [upd]) <;> omega
  | charge _ e ih | throttle _ e ih =>
    rw [(inc_step e).2, below _ _ _ _ (by left; decide)]
    simp [upd]; omega
  | @book c d g u z n a w r f cpu _ e ih =>
    rw [(inc_step e).2]
    have := replace c.mem (slot cpu) (c.mem (4+slot cpu)+1) 256 (by unfold slot; omega)
    rw [show upd c.mem (4+slot cpu) _ 2 = c.mem 2 from ite_eq_right (by omega),
        show upd c.mem (4+slot cpu) _ 3 = c.mem 3 from ite_eq_right (by omega)]
    omega
  | @pay c d g u z n a w r f cpu v _ e ih =>
    obtain ⟨_, ho, hm⟩ := cas_step e
    rw [hm, ite_eq_left rfl]
    have := replace c.mem (slot cpu) v 256 (by unfold slot; omega)
    rw [show upd c.mem (4+slot cpu) v 2 = c.mem 2 from ite_eq_right (by omega),
        show upd c.mem (4+slot cpu) v 3 = c.mem 3 from ite_eq_right (by omega)]
    omega

theorem settled (h : Run s b cap p hi c g u z n 0 0 0 f)
    (hs : s ≤ cap) (hb : b ≤ hi) (hp : 0 < p) :
    c.mem 2 = g + total c.mem 256 ∧ c.mem 3 = total c.mem 256 + f ∧
    c.mem 2 ≤ s + (hi-b)/p + total c.mem 256 := by
  have := quota_bound (project h) hs hb hp
  have := accounting h
  omega

/-! ## Executable paths and replay

At a quiet call/iteration, the first CAS on each visited site succeeds.
Replay the computed effects in `Run`, using one fresh TSO thread per dynamic
locked operation with live operands preloaded. This projection erases local
work, read-only snapshots (no buffered aliases) and CPU identity. It is
an existence theorem, not that arbitrary callers start with such code.
-/
abbrev Mem := Nat → Nat

def bump (m : Mem) (j : Nat) := upd m j (m j + 1)

def chargeOn (cpu : Nat) (m : Mem) : Mem :=
  let c := bump m 2
  if m 1 = 0 then bump (bump c 3) (4+slot cpu) else upd c 1 (m 1 - 1)

def refill (cap p now : Nat) (m : Mem) : Mem :=
  let k := mint (m 0) now p
  if k = 0 then m else upd (upd m 0 (m 0 + k*p)) 1 (min cap (m 1+k))

def round (cpu cap p now : Nat) (m : Mem) : Mem :=
  let j := 4 + slot cpu
  if m j = 0 then m else
    let t := refill cap p now m
    if t 1 = 0 then t else upd (upd t 1 (t 1 - 1)) j (m j - 1)

/-- Extensible retirement witness, suffix is unused initial code. -/
def Real (s b cap p hi : Nat) (m : Mem) (g u z n a w r f : Nat) : Prop :=
  ∀ tail : List Th, ∃ front : List Th, Run s b cap p hi ⟨front ++ tail, m⟩ g u z n a w r f

def Boundary (s b cap p hi : Nat) (m : Mem) :=
  ∃ g u z n f, Real s b cap p hi m g u z n 0 0 0 f

variable {m : Mem}

theorem initial (hm : m 0 = b) (ht : m 1 = s) (hc : m 2 = 0) (hw : m 3 = 0)
    (hd : total m 256 = 0) : Boundary s b cap p hi m :=
  ⟨0,0,0,0,0, fun _ => ⟨[], .init hm ht hc hw hd⟩⟩

private theorem extendInc {j G U Z N A W R F : Nat}
    (h : Real s b cap p hi m g u z n a w r f)
    (site : ∀ {c d}, Run s b cap p hi c g u z n a w r f → Inc c d j →
      Run s b cap p hi d G U Z N A W R F) : Real s b cap p hi (bump m j) G U Z N A W R F := by
  intro tail
  let x := upd (upd r0 1 j) 3 1
  obtain ⟨l, hl⟩ := h (⟨[.xadd 4 1 3], x, []⟩ :: tail)
  refine ⟨l ++ [⟨[], upd x 4 (m j), []⟩], site hl ?_⟩
  refine ⟨l.length, by simp, [], x, [], upd x 4 (m j), ?_, rfl, rfl, rfl, ?_⟩ <;> simp

private theorem extendCas {j v G U Z N A W R F : Nat}
    (h : Real s b cap p hi m g u z n a w r f)
    (site : ∀ {c d}, Run s b cap p hi c g u z n a w r f → Cas c d j (m j) v (m j) →
      Run s b cap p hi d G U Z N A W R F) : Real s b cap p hi (upd m j v) G U Z N A W R F := by
  intro tail
  let x := upd (upd (upd r0 1 j) 2 (m j)) 3 v
  obtain ⟨l, hl⟩ := h (⟨[.cmpxchg 4 1 2 3], x, []⟩ :: tail)
  refine ⟨l ++ [⟨[], upd x 4 (m j), []⟩], site hl ?_⟩
  refine ⟨l.length, by simp, [], x, [], upd x 4 (m j), ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩ <;>
    simp [exec1, x, upd]

theorem charge_replay (h : Boundary s b cap p hi m) (cpu : Nat) :
    Boundary s b cap p hi (chargeOn cpu m) := by
  obtain ⟨g,u,z,n,f,h⟩ := h
  have hc := extendInc h Run.charge
  unfold chargeOn
  split
  · exact ⟨_,_,_,_,_, extendInc (extendInc hc Run.throttle) (Run.book (cpu := cpu))⟩
  · exact ⟨g+1,u,z,n,f, extendCas (j := 1) hc (fun h e => Run.direct h (by
      show 0 < m 1; omega) e)⟩

theorem refill_replay (h : Boundary s b cap p hi m) {now} (hn : now ≤ hi) :
    Boundary s b cap p hi (refill cap p now m) := by
  simp only [refill]
  split
  · exact h
  · obtain ⟨g,u,z,n,f,h⟩ := h
    let k := mint (m 0) now p
    have hk : 0 < k := by unfold k; omega
    have hc : Real s b cap p hi (upd m 0 (m 0 + k*p)) g (u+k) z (n+k) 0 0 0 f := by
      apply extendCas (j := 0) h
      intro c d hr e
      simpa using Run.claim hr hn rfl hk e
    refine ⟨g,u+k-k,z+(m 1+k-cap),n+k,f, extendCas (j := 1) hc ?_⟩
    intro c d hr e
    simpa [upd] using Run.credit (k := k) hr (by omega) e

@[simp] theorem refill_slot (cpu cap p now : Nat) (m : Mem) :
    refill cap p now m (4+slot cpu) = m (4+slot cpu) := by
  unfold refill; split <;> simp [upd, show 4+slot cpu ≠ 1 by omega]

theorem round_replay (h : Boundary s b cap p hi m) (cpu : Nat) {now} (hn : now ≤ hi) :
    Boundary s b cap p hi (round cpu cap p now m) := by
  simp only [round]
  split
  · exact h
  · obtain ⟨g,u,z,n,f,h⟩ := refill_replay h hn
    split
    · exact ⟨_,_,_,_,_,h⟩
    · let t := refill cap p now m
      have hr : Real s b cap p hi (upd t 1 (t 1-1)) (g+1) u z n 0 0 1 f :=
        extendCas (j := 1) h (fun h e => Run.reserve (t := t 1) h (by unfold t; omega) e)
      refine ⟨g+1,u,z,n,f+1, extendCas (j := 4+slot cpu) hr ?_⟩
      intro c d hc e
      have eq : upd t 1 (t 1-1) (4+slot cpu) = m (4+slot cpu)-1+1 := by
        rw [show upd t 1 (t 1-1) (4+slot cpu) = t (4+slot cpu) from ite_eq_right (by omega)]
        unfold t; rw [refill_slot]; omega
      rw [eq] at e
      exact Run.pay hc e

/-! ## Liveness of pay_on

The trace is sampled at loop guards on one slot, extended by stuttering on
exit. Include stalled steps if needed. During this drain no new bookings
on this slot. Outside a quiet window interference may arbitrarily change
bucket words, but on this slot there can only be a failed/stalled attempt
or a completed decrement. Fairness: unless already done, eventually get
a whole uncontended iteration at least one period beyond *its starting*
last. Includes scheduling, return of service_pending and CAS progress in
such a window. Not implied by a ticking TSC and CPU scheduling alone.
No need for an infinite nonwrapping TSC: fairness is conditional on debt.
-/
def owed (cpu : Nat) (m : Mem) := m (4 + slot cpu)

theorem round_effect (cpu cap p now : Nat) (m : Mem) :
    owed cpu (round cpu cap p now m) =
      if refill cap p now m 1 = 0 then owed cpu m else owed cpu m - 1 := by
  simp only [round, owed]
  split <;> split <;> simp_all [upd]

theorem quiet_decrease {now cpu : Nat} (hp : 0 < p) (hc : 0 < cap)
    (he : m 0 + p ≤ now) (hd : 0 < owed cpu m) :
    owed cpu (round cpu cap p now m) < owed cpu m := by
  have h := refill_floor (l := m 0) (now := now) hp
  have hk : mint (m 0) now p ≠ 0 := by
    intro e; rw [e, Nat.zero_mul] at h; omega
  rw [round_effect]
  simp [refill, hk, upd, Nat.ne_of_gt hc]; omega

/-- Quiet or contended iterations, overapproximating the latter's outcome. -/
inductive Iter (cpu cap p now : Nat) (m : Mem) : Mem → Prop
  | quiet : Iter cpu cap p now m (round cpu cap p now m)
  | stall {d} : owed cpu d = owed cpu m → Iter cpu cap p now m d
  | paid {d} : owed cpu d = owed cpu m - 1 → Iter cpu cap p now m d

def Fair (cpu cap p : Nat) (clock : Nat → Nat) (x : Nat → Mem) : Prop :=
  ∀ i, 0 < owed cpu (x i) → ∃ j, i ≤ j ∧ (owed cpu (x j) = 0 ∨
    (x j 0 + p ≤ clock j ∧ x (j+1) = round cpu cap p (clock j) (x j)))

theorem drain {cpu : Nat} {clock : Nat → Nat} {x : Nat → Mem}
    (hp : 0 < p) (hc : 0 < cap) (steps : ∀ i, Iter cpu cap p (clock i) (x i) (x (i+1)))
    (fair : Fair cpu cap p clock x) : ∃ i, ∀ j, i ≤ j → owed cpu (x j) = 0 := by
  have dec : ∀ i, owed cpu (x (i+1)) ≤ owed cpu (x i) := by
    intro i
    generalize eq : x (i+1) = y
    have h := steps i
    rw [eq] at h
    cases h with
    | quiet => rw [round_effect]; split <;> omega
    | stall h | paid h => omega
  have mono : ∀ i j, i ≤ j → owed cpu (x j) ≤ owed cpu (x i) := by
    intro i j h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (dec _) ih
  have reach : ∀ k i, owed cpu (x i) ≤ k → ∃ j, owed cpu (x j) = 0 := by
    intro k
    induction k with
    | zero => intro i h; exact ⟨i, by omega⟩
    | succ k ih =>
      intro i h
      by_cases e : owed cpu (x i) = 0
      · exact ⟨i,e⟩
      obtain ⟨j, hij, hj⟩ := fair i (by omega)
      have := mono i j hij
      by_cases d : owed cpu (x j) = 0
      · exact ⟨j,d⟩
      obtain ⟨he,hr⟩ := hj.resolve_left d
      apply ih (j+1)
      rw [hr]
      have := quiet_decrease (cpu := cpu) hp hc he (by omega)
      omega
  obtain ⟨i,hi⟩ := reach _ 0 (Nat.le_refl _)
  exact ⟨i, fun j h => Nat.eq_zero_of_le_zero (hi ▸ mono i j h)⟩

/-- Without competitors, it suffices that the clock can reach one more
period while debt remains. A sub-period attempt does not advance last. -/
theorem solo_fair {cpu : Nat} {clock : Nat → Nat} {x : Nat → Mem} (hp : 0 < p)
    (steps : ∀ i, x (i+1) = round cpu cap p (clock i) (x i))
    (ticks : ∀ i, 0 < owed cpu (x i) → ∃ j, i ≤ j ∧ x i 0 + p ≤ clock j) :
    Fair cpu cap p clock x := by
  intro i hd
  obtain ⟨j,hij,hj⟩ := ticks i hd
  apply Classical.byContradiction; intro h
  have same : ∀ k, i ≤ k → x k 0 = x i 0 := by
    intro k hk
    induction hk with
    | refl => rfl
    | @step k hk ih =>
      have lt : clock k < x k 0 + p := Nat.lt_of_not_ge fun he =>
        h ⟨k,hk,.inr ⟨he,steps k⟩⟩
      have hz : mint (x k 0) (clock k) p = 0 := Nat.div_eq_of_lt (by omega)
      rw [steps k]
      simp only [round, refill, hz, ↓reduceIte]
      split <;> first | exact ih | split <;> simp [upd, ih, show 0 ≠ 4+slot cpu by omega]
  exact h ⟨j,hij,.inr ⟨by rw [same j hij]; exact hj, steps j⟩⟩

/-- Negative control: zero burst is legal in set(), and defeats even
    uninterrupted attempts no matter how far the clock advances. -/
theorem zero_burst_stuck (cpu p now : Nat) (h : m 1 = 0) :
    owed cpu (round cpu 0 p now m) = owed cpu m := by
  rw [round_effect]; unfold refill; split <;> simp [h, upd]

theorem other_slot {cpu other : Nat} (h : slot cpu ≠ slot other) (now : Nat) :
    owed other (chargeOn cpu m) = owed other m ∧
    owed other (round cpu cap p now m) = owed other m := by
  have e : 4+slot other ≠ 4+slot cpu := by omega
  have e1 : 4+slot other ≠ 1 := by omega
  have e2 : 4+slot other ≠ 2 := by omega
  have e3 : 4+slot other ≠ 3 := by omega
  constructor
  · simp only [chargeOn, owed, bump]
    split <;> simp only [upd, e, e1, e2, e3, ↓reduceIte]
  · simp only [round, owed]
    split
    · rfl
    · split <;> simp only [upd, e, e1, ↓reduceIte, refill_slot]

/-- A rival charge between refill_at and try_take can steal the sole
    token every period. Repeat this lemma with the new last, even when
    clocks tick and both CPUs run. -/
theorem rival_steals {cpu other : Nat} (h : slot cpu ≠ slot other) (hp : 0 < p)
    (empty : m 1 = 0) :
    let d := chargeOn other (refill 1 p (m 0+p) m)
    d 0 = m 0+p ∧ d 1 = 0 ∧ owed cpu d = owed cpu m := by
  have hm : mint (m 0) (m 0+p) p = 1 := by simp [mint, Nat.div_self hp]
  dsimp only
  rw [(other_slot (cap := 1) (p := p) (Ne.symm h) 0).1]
  simp only [owed, refill_slot]
  simp [chargeOn, bump, refill, hm, empty, upd]

end FormLang.Sys.Tso.Ipi.Debt
