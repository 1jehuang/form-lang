import FormLang.Sys.Tso

/-!
# IPI bucket and idle kick (M4.5)

Manual correspondence to rust-kernel 9b2fada2b82a, paths under `crates/`.
Assume Tso's aligned WB word model, faithful control flow, Acquire loads and
Release stores as mov, AcqRel CAS (including weak) as lock cmpxchg. No Rust
compiler correctness, fairness, or progress claim.

`hal/src/ipi_bucket.rs`, `ipi_charge.rs`: project an arbitrary CPU population's
execution onto `last` (0) and `tokens` (1). Fixed positive period, fixed burst,
start <= burst, no concurrent set, no aliases or buffered plain writes to
these fields. Nat arithmetic models the nonwrapping values. History annotates
actual system steps with the three CAS sites, allowing even arbitrary stale
expected values (loads and Err retries), and all other steps preserving the
projection. `claim` uses mint after k != 0. Only a winning claim issues k
credits. `credit` requires unspent units (caller owns the successful claim,
retries until first success, no reuse), allowing arbitrary splits and delays
as an overapproximation. `take` is try_take after take(cur,1) succeeded.
`hi` bounds all refill timestamps. Grants count successful takes, **not**
sends: `ipi_quota.rs` also sends on debt. Debt accounting is separate.
-/
namespace FormLang.Sys.Tso.Ipi
open Isa

/-- Register-renamed CAS retirement, result in r4. -/
def Cas (c d : Cfg) (addr expected desired old : Nat) : Prop :=
  ∃ i, ∃ h : i < c.ths.length, ∃ p r b t,
    c.ths[i] = ⟨.cmpxchg 4 1 2 3 :: p, r, b⟩ ∧
    r 1 = addr ∧ r 2 = expected ∧ r 3 = desired ∧
    exec1 (.cmpxchg 4 1 2 3) r b c.mem = some (t, [], d.mem) ∧
    t 4 = old ∧ d.ths = c.ths.set i ⟨p, t, []⟩

theorem cas_step {c d a e v o} (h : Cas c d a e v o) : Step c d ∧
    o = c.mem a ∧ d.mem = (if o = e then upd c.mem a v else c.mem) := by
  obtain ⟨i, hi, p, r, b, t, ht, rfl, rfl, rfl, hx, rfl, hd⟩ := h
  refine ⟨⟨i, hi, ⟨p, t, []⟩, d.mem, by rw [ht]; exact .exec hx,
    by rw [← hd]⟩, ?_⟩
  cases b <;> simp [exec1] at hx
  obtain ⟨rfl, hm⟩ := hx
  simp [upd, ← hm]

def mint (l now period : Nat) := (now - l) / period

inductive History (start base burst period hi : Nat) : Cfg → Nat → Nat → Nat → Nat → Prop
  | init {c : Cfg} : c.mem 0 = base → c.mem 1 = start → History start base burst period hi c 0 0 0 0
  | other {c d g u z n} : History start base burst period hi c g u z n → Step c d →
      d.mem 0 = c.mem 0 → d.mem 1 = c.mem 1 → History start base burst period hi d g u z n
  | claim {c d g u z n l now k o} : History start base burst period hi c g u z n →
      now ≤ hi → k = mint l now period → 0 < k → Cas c d 0 l (l + k * period) o →
      History start base burst period hi d g (u + if o = l then k else 0) z
        (n + if o = l then k else 0)
  | credit {c d g u z n t k o} : History start base burst period hi c g u z n →
      k ≤ u → Cas c d 1 t (min burst (t + k)) o →
      History start base burst period hi d g (u - if o = t then k else 0)
        (z + if o = t then t + k - burst else 0) n
  | take {c d g u z n t o} : History start base burst period hi c g u z n →
      0 < t → Cas c d 1 t (t - 1) o →
      History start base burst period hi d (g + if o = t then 1 else 0) u z n

variable {s b cap p hi g u z n : Nat} {c : Cfg}

private theorem snoc {a b c : Cfg} (h : Reach a b) (e : Step b c) : Reach a c := by
  induction h with
  | refl => exact .step e (.refl _)
  | step hs _ ih => exact .step hs (ih e)

theorem history_reachable (h : History s b cap p hi c g u z n) :
    ∃ a, a.mem 0 = b ∧ a.mem 1 = s ∧ Reach a c := by
  induction h with
  | init hl ht => exact ⟨_, hl, ht, .refl _⟩
  | other _ he _ _ ih =>
    obtain ⟨a, hl, ht, hr⟩ := ih
    exact ⟨a, hl, ht, snoc hr he⟩
  | claim _ _ _ _ hc ih | credit _ _ hc ih | take _ _ hc ih =>
    obtain ⟨a, hl, ht, hr⟩ := ih
    exact ⟨a, hl, ht, snoc hr (cas_step hc).1⟩

/-- Every annotated prefix, including interrupted refills. Counters are
    granted, unspent, capped and minted, respectively. -/
theorem quota_conservation (h : History s b cap p hi c g u z n)
    (hs : s ≤ cap) (hb : b ≤ hi) :
    g + c.mem 1 + u + z = s + n ∧ c.mem 1 ≤ cap ∧
    c.mem 0 = b + n * p ∧ c.mem 0 ≤ hi := by
  induction h with
  | init hl ht => simp [hl, ht, hs, hb]
  | other _ _ hl ht ih => rwa [hl, ht]
  | @claim c d g u z n l now k o _ hn hk hk' hc ih =>
    obtain ⟨_, ho, hd⟩ := cas_step hc
    have hmul : k * p ≤ now - l := hk ▸ Nat.div_mul_le_self _ _
    by_cases e : o = l <;> simp [hd, e, upd, Nat.add_mul] <;> omega
  | credit _ hk hc ih =>
    obtain ⟨_, ho, hd⟩ := cas_step hc
    rw [hd]; split <;> simp_all [upd] <;> omega
  | take _ ht hc ih =>
    obtain ⟨_, ho, hd⟩ := cas_step hc
    rw [hd]; split <;> simp_all [upd] <;> omega

theorem quota_bound (h : History s b cap p hi c g u z n)
    (hs : s ≤ cap) (hb : b ≤ hi) (hp : 0 < p) : g ≤ s + (hi - b) / p := by
  have hv := quota_conservation h hs hb
  have : n ≤ (hi - b) / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  omega

/-- Both legal refill exits establish a period floor. On Err the kernel
    retries with the returned old value, it does not take either exit. -/
theorem refill_floor {l now : Nat} (hp : 0 < p) :
    now < (l + mint l now p * p) + p := by
  have := Nat.mod_add_div (now - l) p
  have := Nat.mod_lt (now - l) hp
  unfold mint
  rw [Nat.mul_comm]
  omega

/-- Two CPUs taking the final token. A failed cmpxchg returns zero. -/
def lastToken (op : TOp) : Cfg := ⟨[⟨[op], r0, []⟩, ⟨[op], r0, []⟩], fun _ => 1⟩

theorem single_grant : ∀ d, Reach (lastToken (.cmpxchg 4 1 3 7)) d → Final d →
    reg d 0 4 + reg d 1 4 = 1 ∧ d.mem 0 = 0 :=
  forall_final_of_check _ _ (by decide +kernel)

/-- Mutant: store unconditionally, both return success on stale cur=1.
    Use actual load/store instructions to witness both snapshots. -/
def plainTake : Cfg := { init [[ldX 4, .basic (.st 1 7)], [ldX 4, .basic (.st 1 7)]] with
  mem := fun _ => 1 }

theorem double_grant : ∃ d, Reach plainTake d ∧ Final d ∧ bothOne d ∧ d.mem 0 = 0 :=
  exists_final_of_check _ _ (by decide +kernel)

/-- `loom_ipi_bucket` clocks 10,25 and period 10. Both sampled last=0.
    If 10 wins first, 25 must retry from the returned 10 to reach 20.
    If 25 wins first, the extra CAS 0 -> 20 fails and stutters on last (no credit
    modeled here), and the 10 caller computes k=0 on retry. -/
def refillRace (retry : Bool) : Cfg :=
  let r := upd (upd r0 3 10) 6 20
  ⟨[⟨[.cmpxchg 4 1 7 3], r, []⟩,
    ⟨[.cmpxchg 4 1 7 6] ++ (if retry then [.cmpxchg 5 1 4 6] else []), r, []⟩],
    fun _ => 0⟩

theorem retry_claims_periods : ∀ d, Reach (refillRace true) d → Final d → d.mem X = 20 :=
  forall_final_of_check _ _ (by decide +kernel)

theorem give_up_loses_period : ∃ d, Reach (refillRace false) d ∧ Final d ∧
    reg d 1 4 = 10 ∧ d.mem X = 10 :=
  exists_final_of_check _ _ (by decide +kernel)

/-! ## `kernel/src/runq.rs` and `modelcheck/src/kernel_idle_kick.rs`

One fresh enqueue and one idle pick, no intervening removal, expiration,
other scheduler action or change of eligibility. Assume the scheduler lock
serializes them. Split at the first owner's critical section, projecting
away unrelated state and failed spin iterations. We check the **successful**
CAS handoff (r4 = 0). The suffix on CAS failure isn't executed in Rust and
is ignored. Lock initially held, release mov, Acquire lock cmpxchg
(`hal/src/spinlock.rs`). Initially empty buffers. X = ready for this CPU,
Y = kicked[cpu], r8 addresses lock, r9 addresses pending resched interrupt.

`pick_next_on` clears kicked before testing ready. If the pick comes first,
assume current=None and this is the first eligible remote idle CPU in
`kick_for` (in particular a BSP-only task woken remotely). Test even with a
stale kicked bit initially true. Enqueue sets ready, checks kicked, marks it,
then invokes Kicker. We check the guard separately from the send path: project out ready
for the guard and kicked for the latch (independent addresses, no other
writers). The mark itself is local to the lock holder in this scenario. The
`xchg` of pending models the Shuttle SeqCst latch, **not** LAPIC MMIO.
Assume reliable latching, IF=0 until sti;hlt, no intervening consumption.
A swap at the halt boundary either catches the IPI or leaves it pending
for later delivery. No proof of hardware interrupt delivery or scheduling.
-/

def target (online limit me : Nat) (idle kicked allowed : Nat → Bool) :=
  (List.range (min online limit)).find? fun i =>
    idle i && decide (i ≠ me) && !kicked i && allowed i

theorem remote_bsp {online limit me : Nat} {idle kicked allowed : Nat → Bool}
    (ho : 0 < online) (hl : 0 < limit) (hm : me ≠ 0)
    (hi : idle 0 = true) (hk : kicked 0 = false) (ha : allowed 0 = true) :
    target online limit me idle kicked allowed = some 0 := by
  unfold target
  obtain ⟨n, hn⟩ : ∃ n, min online limit = n + 1 := ⟨min online limit - 1, by omega⟩
  rw [hn, List.range_succ_eq_map]
  simp [hi, hk, ha, Ne.symm hm]

def handoff (owner next : List TOp) (stale : Nat) : Cfg :=
  let r := upd (upd r0 8 2) 9 3
  ⟨[⟨owner, r, []⟩, ⟨.cmpxchg 4 8 7 3 :: next, r, []⟩],
    fun a => if a = 2 then 1 else if a = Y then stale else 0⟩

def unlock : TOp := .basic (.st 8 7)
def clearKick : TOp := .basic (.st 2 7)
def consume (rd : Nat) : TOp := .xchg rd 9 7

/-- Waker first: even eliding any ordering from sending an interrupt,
    the release publishes the queue insertion to pick_next_on. -/
theorem enqueue_before_pick : ∀ d,
    Reach (handoff [stX, unlock] [clearKick, ldX 5] 0) d → Final d →
    (reg d 1 4 = 0 → reg d 1 5 = 1) :=
  forall_final_of_check _ _ (by decide +kernel)

theorem kicked_cleared : ∀ d,
    Reach (handoff [clearKick, unlock] [ldY 5, stY] 1) d → Final d →
    (reg d 1 4 = 0 → reg d 1 5 = 0 ∧ d.mem Y = 1) :=
  forall_final_of_check _ _ (by decide +kernel)

def idleFirst (send early : Bool) : Cfg :=
  handoff ([ldX 5, unlock] ++ (if early then [consume 10] else []) ++ [consume 6])
    ([stX] ++ if send then [.xchg 6 9 3] else []) 1

abbrev missed (d : Cfg) := reg d 1 4 = 0 ∧ reg d 0 5 = 0 ∧ d.mem X = 1 ∧
  reg d 0 6 = 0 ∧ d.mem 3 = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pick_before_enqueue : ∀ d, Reach (idleFirst true false) d → Final d →
    (reg d 1 4 = 0 → reg d 0 5 = 0 ∧ d.mem X = 1 ∧
      (reg d 0 6 = 1 ∨ d.mem 3 = 1)) :=
  forall_final_of_check _ _ (by decide +kernel)

/-- Mutants from the Shuttle test: missing hook and handler eating the
    kick after unlock but before halt. -/
theorem no_kicker_misses : ∃ d, Reach (idleFirst false false) d ∧ Final d ∧ missed d :=
  exists_final_of_check _ _ (by decide +kernel)

theorem if_enabled_misses : ∃ d, Reach (idleFirst true true) d ∧ Final d ∧ missed d ∧
    reg d 0 10 = 1 :=
  exists_final_of_check _ _ (by decide +kernel)

end FormLang.Sys.Tso.Ipi
