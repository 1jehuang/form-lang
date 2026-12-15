import FormLang.Architecture.ServiceResidentTrafficPoll

/-!
# Sharp poll bounds from a status supply

B is a readiness bound on ordinary byte transfers, at most the checked
million-poll budget. D is an independent assumption on low mask bytes,
including the final drain. Windows count LSR reads including the hit. Only
the actual direction and windows of this schedule constrain the environment.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open ServicePilotSerial (transfer)
open ServicePilotWirePoll (Status)

def window (B D : Nat) (op : Op) := if op.waits then D else B

def budget (B D : Nat) (ops : List Op) := (ops.map (window B D)).sum

theorem budget_eq (B D : Nat) (ops : List Op) :
    budget B D ops = (ops.length-idles ops)*B + idles ops*D := by
  induction ops with
  | nil => simp [budget, idles]
  | cons op ops ih =>
    have le : idles ops ≤ ops.length := List.filter_sublist.length_le
    have count : idles (op::ops) = if op.waits then idles ops + 1 else idles ops := by
      cases test : op.waits <;> simp [idles, test]
    change window B D op + budget B D ops = _
    rw [ih, List.length_cons, count, window]
    cases test : op.waits
    · simp only [Bool.false_eq_true, ↓reduceIte, show ops.length+1-idles ops =
        ops.length-idles ops+1 by omega, Nat.succ_mul]
      omega
    · simp only [ite_true, Nat.add_sub_add_right, Nat.succ_mul]
      omega

/-- No line error through the first hit, and no skipped ready observation.
`i` and `j` select a half-open interval of one shared status stream. -/
inductive Supply (s : Status) (B D : Nat) : Nat → List Op → Nat → Prop where
  | done (i : Nat) : Supply s B D i [] i
  | cons {i n j : Nat} {op : Op} {ops : List Op} (within : n < window B D op)
      (miss : Quiet s op.transmit i n) (hit : Ready s op.transmit (i+n))
      (tail : Supply s B D (i+n+1) ops j) : Supply s B D i (op::ops) j

variable {s t : Status} {B D E i j n : Nat} {op : Op} {ops : List Op}

theorem Supply.progress (env : Supply s B D i ops j) (cap : B ≤ 1000000) :
    Walk s i ops j true ops ∧ i + ops.length ≤ j ∧ j ≤ i + budget B D ops := by
  induction env with
  | done => exact ⟨.done _, Nat.le_refl _, Nat.le_refl _⟩
  | @cons i n j op ops lt miss hit _ ih =>
    have bound (fixed : op.waits = false) : n < 1000000 := by
      rw [window, fixed, ite_eq_right (by decide)] at lt
      omega
    refine ⟨.move (ready miss hit bound) ih.1, ?_, ?_⟩
    · rw [List.length_cons]; omega
    · change j ≤ i + (window B D op + budget B D ops)
      omega

private theorem Supply.weaken (env : Supply s B D i ops j) (larger : D ≤ E) :
    Supply s B E i ops j := by
  induction env with
  | done => exact .done _
  | @cons i n j op ops lt miss hit _ ih =>
    refine .cons ?_ miss hit ih
    unfold window at lt ⊢
    cases test : op.waits <;> simp [test] at lt ⊢ <;> omega

private theorem from_transfer {tx : Bool} {fuel : Nat}
    (ok : transfer s tx i fuel = (j,true)) :
    ∃ n < fuel, j = i+n+1 ∧ Quiet s tx i n ∧ Ready s tx (i+n) := by
  induction fuel generalizing i with
  | zero => simp [transfer] at ok
  | succ fuel ih =>
    rw [transfer] at ok
    by_cases bad : s i &&& 0x1e ≠ 0
    · rw [ite_eq_left (bne_iff_ne.mpr bad)] at ok; cases ok
    have clean := Decidable.byContradiction (p := s i &&& 0x1e = 0) bad
    rw [ite_eq_right (fun h => bne_iff_ne.mp h clean)] at ok
    by_cases busy : s i &&& (if tx then 0x20 else 1) = 0
    · rw [ite_eq_right (fun h => bne_iff_ne.mp h busy)] at ok
      obtain ⟨n,lt,eq,quiet,hit⟩ := ih ok
      refine ⟨n+1,by omega,by omega,?_,?_⟩
      · intro k h
        cases k with
        | zero => exact ⟨clean,busy⟩
        | succ k => rw [show i+k.succ = i+1+k by omega]; exact quiet _ (by omega)
      · rw [show i+(n+1) = i+1+n by omega]; exact hit
    · rw [ite_eq_left (bne_iff_ne.mpr busy)] at ok
      cases ok
      exact ⟨0, Nat.zero_lt_succ _, rfl, by intro k lt; omega, clean, busy⟩

private theorem Poll.supply (ok : Poll s i op j true) :
    ∃ n, j = i+n+1 ∧ Quiet s op.transmit i n ∧ Ready s op.transmit (i+n) ∧
      (op.waits = false → n < 1000000) := by
  rw [Poll] at ok
  split at ok
  · rename_i idle
    obtain ⟨n,eq,prior,last⟩ := ok
    have rx : op.transmit = false := by cases op <;> simp_all [Op.transmit, Op.waits]
    rw [rx]
    refine ⟨n,eq,?_,?_,by simp [idle]⟩
    · intro k lt
      have miss := prior k lt
      rw [idleAt, idle_pc] at miss
      by_cases a : s (i+k) &&& 0x1e = 0 <;> by_cases b : s (i+k) &&& 1 = 0 <;>
        simp [a,b] at miss ⊢
    · rw [idleAt, idle_pc] at last
      by_cases a : s (i+n) &&& 0x1e = 0 <;> by_cases b : s (i+n) &&& 1 = 0 <;>
        simp [Ready,a,b] at last ⊢
  · obtain ⟨n,lt,eq,miss,hit⟩ := from_transfer ok
    exact ⟨n,eq,miss,hit,fun _ => lt⟩

/-- The supply condition is exact when ordinary transfers get the full
budget and no a priori deadline is required for low mask bytes. -/
theorem success_iff : Walk s i ops j true ops ↔ ∃ D, Supply s 1000000 D i ops j := by
  refine ⟨?_,fun ⟨_,env⟩ => (env.progress (Nat.le_refl _)).1⟩
  intro run
  induction ops generalizing i with
  | nil => cases run; exact ⟨0, .done _⟩
  | cons op ops ih =>
    cases run with
    | move poll more =>
      obtain ⟨n,rfl,miss,hit,lt⟩ := poll.supply
      obtain ⟨d,tail⟩ := ih more
      refine ⟨d+n+1, .cons ?_ miss hit (tail.weaken (by omega))⟩
      rw [window]
      split
      · omega
      · rename_i fixed; exact lt (Bool.eq_false_iff.mpr fixed)

private theorem first_hit {tx : Bool} (hit : ServicePilotWirePoll.ready (s (i+n)) tx)
    (clean : ∀ k ≤ n, s (i+k) &&& 0x1e = 0) :
    ∃ k ≤ n, Quiet s tx i k ∧ Ready s tx (i+k) := by
  induction n generalizing i with
  | zero => exact ⟨0, Nat.le_refl _, by intro k lt; omega, clean 0 (Nat.le_refl _), hit⟩
  | succ n ih =>
    by_cases miss : s i &&& (if tx then 0x20 else 1) = 0
    · have tail : ServicePilotWirePoll.ready (s (i+1+n)) tx := by
        rw [show i+1+n = i+n.succ by omega]; exact hit
      obtain ⟨k,le,prior,last⟩ := ih tail (by
        intro j hj; rw [show i+1+j = i+(j+1) by omega]; exact clean _ (by omega))
      refine ⟨k+1, by omega, ?_, ?_⟩
      · intro j lt
        cases j with
        | zero => exact ⟨clean 0 (by omega),miss⟩
        | succ j => rw [show i+j.succ = i+1+j by omega]; exact prior j (by omega)
      · rw [show i+(k+1) = i+1+k by omega]; exact last
    · exact ⟨0, by omega, by intro k lt; omega, clean 0 (by omega), miss⟩

/-- The prior uniform condition on every direction and start index also
suffices. This stronger condition is not needed for long idle gaps. -/
theorem uniform (fair : ServicePilotWirePoll.Within s B) (i : Nat) (ops : List Op) :
    ∃ j, Supply s B B i ops j := by
  induction ops generalizing i with
  | nil => exact ⟨i,.done _⟩
  | cons op ops ih =>
    obtain ⟨n,lt,hit,clean⟩ := fair i op.transmit
    obtain ⟨k,le,miss,first⟩ := first_hit hit clean
    obtain ⟨j,tail⟩ := ih (i+k+1)
    exact ⟨j,.cons (by simp [window]; omega) miss first tail⟩

private theorem Supply.congr (env : Supply s B D i ops j) (eq : ∀ k ≥ i, t k = s k) :
    Supply t B D i ops j := by
  induction env with
  | done => exact .done _
  | @cons i n j op ops within miss hit _ ih =>
    refine .cons within ?_ ?_ (ih (by intro k h; exact eq k (by omega)))
    · intro k lt
      rw [eq _ (by omega)]
      exact miss k lt
    · unfold Ready; rw [eq _ (by omega)]; exact hit

/-- For *any* schedule, construct one status stream that activates only on
its last permitted observation for every byte. No unrolling large delays. -/
theorem last_ready (B D : Nat) (bpos : 0 < B) (dpos : 0 < D) (i : Nat) (ops : List Op) :
    ∃ s, Supply s B D i ops (i + budget B D ops) := by
  induction ops generalizing i with
  | nil => exact ⟨fun _ => 0, .done _⟩
  | cons op ops ih =>
    let n := window B D op - 1
    have pos : 0 < window B D op := by unfold window; split <;> assumption
    have len : n+1 = window B D op := by unfold n; omega
    obtain ⟨old,rest⟩ := ih (i+n+1)
    let s : Status := fun k => if k < i+n then 0 else if k = i+n then 0x21 else old k
    have quiet : Quiet s op.transmit i n := by
      intro k lt
      simp only [s, ite_eq_left (show i+k < i+n by omega)]
      cases op.transmit <;> decide +kernel
    have hit : Ready s op.transmit (i+n) := by
      simp only [Ready, s, Nat.lt_irrefl, ↓reduceIte]
      cases op.transmit <;> decide +kernel
    have suffix : ∀ k ≥ i+n+1, s k = old k := by
      intro k le
      simp [s, show ¬ k < i+n by omega, show k ≠ i+n by omega]
    change ∃ s, Supply s B D i (op::ops) (i + (window B D op + budget B D ops))
    rw [← Nat.add_assoc, ← len, ← Nat.add_assoc]
    exact ⟨s, .cons (by omega) quiet hit (rest.congr suffix)⟩

#print axioms Supply.progress
#print axioms success_iff
#print axioms last_ready

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
