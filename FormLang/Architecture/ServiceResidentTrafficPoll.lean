import FormLang.Architecture.ServiceResidentTrafficOrder
import FormLang.Architecture.ServiceResidentTrafficSites
import FormLang.Architecture.ServicePilotWirePoll

/-!
# Finite serial progress and cut semantics

One `Status` stream indexes completed COM1 line-status INs, in order. Each
accepted data operation uses the byte in the schedule. Assume successful
port operations, correct RX data supply and return of each intervening
non-serial step, including idle calls before subsequent status reads. No
assumption of a finite idle deadline, delivery by the UART, or elapsed time.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open ServicePilotSerial (transfer)
open ServicePilotWirePoll (Status ByteOp pump)

def Quiet (s : Status) (tx : Bool) (i n : Nat) : Prop := ∀ k < n,
  s (i+k) &&& 0x1e = 0 ∧ s (i+k) &&& (if tx then 0x20 else 1) = 0

def Ready (s : Status) (tx : Bool) (i : Nat) : Prop :=
  s i &&& 0x1e = 0 ∧ s i &&& (if tx then 0x20 else 1) ≠ 0

/-- Low mask byte only. Resumption from the idle gate is not a debit of a
bounded retry counter. A clean miss goes back to the CALL at 0x11e47f. -/
def idleAt (s : Status) (i k : Nat) := idlePC (read resident) (k != 0) (s (i+k))

/-- Last status index is exclusive. The first mask byte has a finite
result exactly at a ready/error exit, never by exhaustion. Every other
byte uses the existing bounded serial transfer with the checked limit. -/
def Poll (s : Status) (i : Nat) (op : Op) (j : Nat) (pass : Bool) : Prop :=
  if op.waits then
    ∃ n, j = i+n+1 ∧ (∀ k < n, idleAt s i k = 0x47f) ∧
      idleAt s i n = (if pass then 0x48f else 0x48b)
  else transfer s op.transmit i (uart op.transmit).limit = (j,pass)

variable {s : Status} {i j k n m : Nat} {op : Op} {tx pass ok : Bool}

private theorem skip (quiet : Quiet s tx i n) (fuel : Nat) :
    transfer s tx i (n+fuel) = transfer s tx (i+n) fuel := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have head := quiet 0 (Nat.zero_lt_succ _)
    have tail : Quiet s tx (i+1) n := by
      intro k lt
      rw [show i+1+k = i+(k+1) by omega]
      exact quiet _ (by omega)
    rw [Nat.succ_add, transfer]
    simp only [Nat.add_zero] at head
    simp only [head.1, head.2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [ih tail, show i+1+n = i+n.succ by omega]

theorem timeout (fixed : op.waits = false) (quiet : Quiet s op.transmit i 1000000) :
    Poll s i op (i+1000000) false := by
  rw [Poll, fixed, ite_eq_right (by decide)]
  exact (skip quiet 0).trans (transfer.eq_1 _ _ _)

private theorem idle_prefix (quiet : Quiet s false i n) : ∀ k < n, idleAt s i k = 0x47f := by
  intro k lt
  have h := quiet k lt
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  simp [idleAt, idle_pc, h.1, h.2]

theorem no_idle_timeout (idle : op.waits) (never : ∀ n, Quiet s false i n) :
    ¬ Poll s i op j pass := by
  rw [Poll, ite_eq_left idle]
  rintro ⟨n, _, _, exit⟩
  rw [idle_prefix (never (n+1)) n (by omega)] at exit
  split at exit <;> contradiction

/-- A line error wins even if readiness is asserted on the same poll.
The failed byte is not transferred. Earlier misses may be arbitrary clean,
not-ready status values, not necessarily the all-zero UART status. -/
theorem errored (quiet : Quiet s op.transmit i n) (bad : s (i+n) &&& 0x1e ≠ 0)
    (fits : op.waits = false → n < 1000000) : Poll s i op (i+n+1) false := by
  rw [Poll]; split
  · rename_i idle
    have rx : op.transmit = false := by cases op <;> simp_all [Op.transmit, Op.waits]
    rw [rx] at quiet
    exact ⟨n, rfl, idle_prefix quiet, by simp [idleAt, idle_pc, bad]⟩
  · rename_i fixed
    have cap := fits (Bool.eq_false_iff.mpr fixed)
    have eq : (uart op.transmit).limit = n+(1000000-n-1+1) := by
      change 1000000 = _; omega
    rw [eq, skip quiet, ServicePilotSerial.error_first bad]

theorem ready (quiet : Quiet s op.transmit i n) (hit : Ready s op.transmit (i+n))
    (fits : op.waits = false → n < 1000000) : Poll s i op (i+n+1) true := by
  rw [Poll]; split
  · rename_i idle
    have rx : op.transmit = false := by cases op <;> simp_all [Op.transmit, Op.waits]
    rw [rx] at quiet hit
    simp only [Ready, Bool.false_eq_true, ↓reduceIte] at hit
    exact ⟨n, rfl, idle_prefix quiet, by simp [idleAt, idle_pc, hit.1, hit.2]⟩
  · rename_i fixed
    have cap := fits (Bool.eq_false_iff.mpr fixed)
    have eq : (uart op.transmit).limit = n+(1000000-n-1+1) := by
      change 1000000 = _; omega
    rw [eq, skip quiet, transfer]
    simp only [hit.1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr hit.2]

theorem Poll.unique (a : Poll s i op j pass) (b : Poll s i op k ok) : j = k ∧ pass = ok := by
  by_cases idle : op.waits
  · rw [Poll, ite_eq_left idle] at a b
    obtain ⟨u, rfl, ap, ae⟩ := a
    obtain ⟨v, rfl, bp, be⟩ := b
    have eq : u = v := by
      have h : ¬ u < v := by intro lt; rw [bp u lt] at ae; split at ae <;> contradiction
      have g : ¬ v < u := by intro lt; rw [ap v lt] at be; split at be <;> contradiction
      omega
    subst v
    rw [ae] at be
    cases pass <;> cases ok <;> simp_all
  · rw [Poll, ite_eq_right idle] at a b
    exact Prod.mk.inj (a.symm.trans b)

/-- The moved operations are indexed separately so failure does not
silently turn a requested data operation into a completed one. -/
inductive Walk (s : Status) : Nat → List Op → Nat → Bool → List Op → Prop where
  | done (i : Nat) : Walk s i [] i true []
  | stop {i j : Nat} {op : Op} {ops : List Op} (bad : Poll s i op j false) :
      Walk s i (op::ops) j false []
  | move {i j k : Nat} {op : Op} {ops : List Op} {pass : Bool} {moved : List Op}
      (good : Poll s i op j true)
      (tail : Walk s j ops k pass moved) : Walk s i (op::ops) k pass (op::moved)

variable {ops pre xs ys : List Op}

theorem Walk.unique (a : Walk s i ops j pass xs) (b : Walk s i ops k ok ys) :
    j = k ∧ pass = ok ∧ xs = ys := by
  induction a generalizing k ok ys with
  | done => cases b; exact ⟨rfl,rfl,rfl⟩
  | stop p =>
    cases b with
    | stop q => exact ⟨(p.unique q).1,rfl,rfl⟩
    | move q _ => cases (p.unique q).2
  | move p _ ih =>
    cases b with
    | stop q => cases (p.unique q).2
    | move q tail =>
      obtain ⟨rfl,_⟩ := p.unique q
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

theorem Walk.append (front : Walk s i pre j true pre) (rest : Walk s j ops k pass xs) :
    Walk s i (pre ++ ops) k pass (pre ++ xs) := by
  induction pre generalizing i with
  | nil => cases front; exact rest
  | cons op pre ih =>
    cases front with
    | move p next => exact .move p (ih next)

theorem Walk.cut (bad : Walk s i ops j false xs) (tail : List Op) :
    Walk s i (ops ++ tail) j false xs := by
  induction ops generalizing i xs with
  | nil => cases bad
  | cons op ops ih =>
    cases bad with
    | stop p => exact .stop p
    | move p next => exact .move p (ih next)

theorem Walk.failed (bad : Walk s i ops j false xs) :
    ∃ k op tail, ops = xs ++ op::tail ∧ Walk s i xs k true xs ∧ Poll s k op j false := by
  induction ops generalizing i xs with
  | nil => cases bad
  | cons op ops ih =>
    cases bad with
    | stop p => exact ⟨_, _, _, rfl, .done _, p⟩
    | move p next =>
      obtain ⟨k, stopped, tail, rfl, before, failed⟩ := ih next
      exact ⟨_, _, _, rfl, .move p before, failed⟩

theorem waiting (b : UInt8) (never : ∀ n, Quiet s false i n) :
    ¬ Walk s i (.idle b :: ops) j pass xs := by
  intro run
  cases run with
  | stop p => exact no_idle_timeout rfl never p
  | move p _ => exact no_idle_timeout rfl never p

/-- Given an already completed prefix, a bad status or a full window of
clean misses has an exact stop index. No later operation can be moved. -/
theorem error_at (front : Walk s i pre j true pre) (quiet : Quiet s op.transmit j n)
    (bad : s (j+n) &&& 0x1e ≠ 0) (fits : op.waits = false → n < 1000000) (tail : List Op) :
    Walk s i (pre ++ op::tail) (j+n+1) false pre := by
  simpa only [List.append_nil] using front.append (Walk.stop (ops := tail) (errored quiet bad fits))

theorem timeout_at (front : Walk s i pre j true pre) (fixed : op.waits = false)
    (quiet : Quiet s op.transmit j 1000000) (tail : List Op) :
    Walk s i (pre ++ op::tail) (j+1000000) false pre := by
  simpa only [List.append_nil] using front.append (Walk.stop (ops := tail) (timeout fixed quiet))

/-- On sections without low mask bytes this relation agrees with the
existing executable pump even on failure, including the exact prefix. -/
def project (ops : List Op) : List ByteOp := ops.map fun op => (op.transmit,op.byte)

theorem bounded_walk (s : Status) (i : Nat) (fixed : idles ops = 0) :
    let r := pump s 1000000 i (project ops)
    ∃ xs, Walk s i ops r.next r.success xs ∧ project xs = r.moved ∧
      r.next ≤ i + ops.length*1000000 := by
  have bound := (ServicePilotWirePoll.account s 1000000 i (project ops)).limit
  rw [show (project ops).length = ops.length by simp [project]] at bound
  suffices h : ∀ (i : Nat) (ops : List Op), idles ops = 0 →
      let r := pump s 1000000 i (project ops)
      ∃ xs, Walk s i ops r.next r.success xs ∧ project xs = r.moved by
    obtain ⟨xs,tr,eq⟩ := h i ops fixed
    exact ⟨xs,tr,eq,bound⟩
  intro i ops h
  induction ops generalizing i with
  | nil => exact ⟨_,.done _,rfl⟩
  | cons op ops ih =>
    have mode : op.waits = false := by
      cases e : op.waits with
      | false => rfl
      | true => simp [idles, e] at h
    have next : idles ops = 0 := by simpa [idles, mode] using h
    simp only [project, List.map_cons, pump]
    generalize test : transfer s op.transmit i 1000000 = t
    obtain ⟨j,pass⟩ := t
    have step : Poll s i op j pass := by rw [Poll, mode, ite_eq_right (by decide)]; exact test
    cases pass with
    | false => exact ⟨_,.stop step,rfl⟩
    | true =>
      obtain ⟨xs,tr,eq⟩ := ih j next
      exact ⟨_,.move step tr,congrArg ((op.transmit,op.byte) :: ·) eq⟩

#print axioms no_idle_timeout
#print axioms Walk.unique
#print axioms error_at
#print axioms timeout_at
#print axioms bounded_walk

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
