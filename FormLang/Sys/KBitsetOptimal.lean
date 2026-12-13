import FormLang.Sys.KBitset

/-!
# Optimal reads for the expanded bitset

The base and length are public. Each word holds one bit, not a packed block.
A deterministic tree can do arbitrary computation between queries and can
read any address. It must work for every filling of unrelated memory. We
count repeated reads, not distinct cache lines, host work or hardware cycles.
-/
namespace FormLang.Sys.KBitset
open Isa KInvoke

def Span (p : Nat) (bits : List Bool) (m : Nat → Nat) : Prop :=
  ∀ i, i < bits.length → m (p+i) = loadCode (encode bits) i

/-- A one-word adversary at every position, even for a nonconstant input. -/
theorem flip_witness (bits : List Bool) (i : Nat) (hi : i < bits.length) :
    ∃ other : List Bool, other.length = bits.length ∧ other.count true ≠ bits.count true ∧
      ∀ j, j ≠ i → loadCode (encode other) j = loadCode (encode bits) j := by
  induction bits generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      refine ⟨(!b) :: bs, rfl, by cases b <;> simp, ?_⟩
      intro j hj
      cases j with
      | zero => contradiction
      | succ => simp [encode, loadCode]
    | succ i =>
      obtain ⟨ys, len, diff, eq⟩ := ih i (by simpa using hi)
      refine ⟨b :: ys, by simp [len], by cases b <;> simp [diff], ?_⟩
      intro j hj
      cases j with
      | zero => rfl
      | succ j => simpa [encode, loadCode] using eq j (by omega)

/-- Any transcript sufficient to fix the answer must cover the entire span. -/
theorem transcript_bound {p bits m} (h : Span p bits m) (reads : List Nat)
    (fixed : ∀ ys mem, ys.length = bits.length → Span p ys mem →
      (∀ a ∈ reads, mem a = m a) → ys.count true = bits.count true) :
    bits.length ≤ reads.length := by
  have sub : List.range' p bits.length ⊆ reads := by
    intro a ha
    rw [List.mem_range'_1] at ha
    obtain ⟨ys, len, diff, eq⟩ := flip_witness bits (a-p) (by omega)
    apply Classical.byContradiction
    intro miss
    apply diff
    apply fixed ys (upd m a (loadCode (encode ys) (a-p))) len
    · intro j hj
      unfold upd
      split
      · congr 1; omega
      · rw [eq j (by omega), h j (by omega)]
    · intro x hx
      exact ite_eq_right (show x ≠ a by intro e; exact miss (e ▸ hx))
  simpa using (List.nodup_range' 1).length_le_of_subset sub

inductive Query where
  | done (answer : Nat)
  | read (address : Nat) (next : Nat → Query)

def Query.run (m : Nat → Nat) : Query → Nat × List Nat
  | .done n => (n, [])
  | .read a next =>
    let r := (next (m a)).run m
    (r.1, a :: r.2)

def Query.Correct (q : Query) (p n : Nat) : Prop :=
  ∀ bits : List Bool, bits.length = n → ∀ m, Span p bits m → (q.run m).1 = bits.count true

theorem Query.replay (q : Query) (m mem : Nat → Nat)
    (agree : ∀ a ∈ (q.run m).2, mem a = m a) : q.run mem = q.run m := by
  induction q with
  | done => rfl
  | read a next ih =>
    simp only [run, List.forall_mem_cons] at agree
    simp only [run, agree.1, ih (m a) agree.2]

/-- Pointwise, not just worst-case. A separate tree is allowed for each size. -/
theorem Query.lower_bound {q : Query} {p bits m} (ok : q.Correct p bits.length)
    (h : Span p bits m) : bits.length ≤ (q.run m).2.length := by
  apply transcript_bound h
  intro ys mem len span agree
  rw [← ok ys len mem span, q.replay m mem agree, ok bits rfl m h]

/-! Extract a sufficient transcript directly from the compiled ISA semantics.
Excluding stores lets us replay with one fixed alternative memory throughout. -/
private theorem replay_step {i pc s pc' t c} (e : stepI i pc s = (pc', t, c))
    (ro : c.get .store = 0) :
    t.mem = s.mem ∧ ∃ reads : List Nat, reads.length = c.get .load ∧
      ∀ mem : Nat → Nat, (∀ a ∈ reads, mem a = s.mem a) →
        stepI i pc {s with mem} = (pc', {t with mem}, c) := by
  cases i with
  | bz | jmp => cases e; exact ⟨rfl, [], rfl, fun _ _ => rfl⟩
  | basic b =>
    cases b <;> cases e
    case st.refl | stw.refl => contradiction
    case ld.refl rd ra =>
      refine ⟨rfl, [s.regs ra], rfl, fun mem h => ?_⟩
      simp only [stepI, execB, h _ (List.mem_singleton_self _)]
    case ldw.refl k rd ra =>
      refine ⟨rfl, [s.regs ra / 8], rfl, fun mem h => ?_⟩
      simp only [stepI, execB, h _ (List.mem_singleton_self _)]
    all_goals exact ⟨rfl, [], rfl, fun _ _ => rfl⟩

theorem readonly_transcript {code pc s stop t c} (e : Steps code pc s stop t c)
    (ro : c.get .store = 0) :
    ∃ reads : List Nat, reads.length = c.get .load ∧
      ∀ mem : Nat → Nat, (∀ a ∈ reads, mem a = s.mem a) →
        Steps code pc {s with mem} stop {t with mem} c := by
  induction e with
  | refl => exact ⟨[], rfl, fun _ _ => .refl⟩
  | step fetch step _ ih =>
    rw [Cost.add_get, Nat.add_eq_zero_iff] at ro
    obtain ⟨same, front, lf, first⟩ := replay_step step ro.1
    obtain ⟨back, lb, rest⟩ := ih ro.2
    refine ⟨front ++ back, by simp [lf, lb], fun mem agree => ?_⟩
    rw [List.forall_mem_append] at agree
    exact .step fetch (first mem agree.1) (rest mem (by rw [same]; exact agree.2))

private theorem guest_post {s t : MSt} {c p} {bits : List Bool}
    (fits : bits.length < 256) (arg : s.regs 0 = 0) (base : s.regs 1 = p)
    (len : s.regs 2 = bits.length) (gas : s.regs 3 = bits.length)
    (span : Span p bits s.mem) (run : Steps guestCode 0 s guestCode.length t c) :
    t.regs 5 = bits.count true ∧ c.get .store = 0 ∧ c.get .load ≤ bits.length := by
  obtain ⟨_, _, e, g⟩ := KGuest.guest_isa s (by omega)
  obtain ⟨rfl, rfl⟩ := Steps.det (by simp [fetch]) run e
  have out := g.output.result
  rw [arg, base, len, gas, count_span bits s.mem 0 p (by simpa using fits) span] at out
  exact ⟨by simpa using out, g.stores, by simpa [len, gas] using g.loads⟩

/-- Every terminating compiled execution on a loaded bitset, with arbitrary
scratch registers and unrelated memory. This is the guest only, not reset. -/
theorem guest_exact {owner epoch p bits s t c}
    (loaded : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (run : Steps guestCode 0 s guestCode.length t c) :
    t.regs 5 = bits.count true ∧ c.get .load = bits.length := by
  have arg : s.regs 0 = 0 := loaded.arg
  have len : s.regs 2 = bits.length := by simpa [request, encode] using loaded.len
  have gas : s.regs 3 = bits.length := by simpa [request, encode] using loaded.gas
  have span : Span p bits s.mem := by simpa [Span, request, encode] using loaded.own
  obtain ⟨answer, ro, upper⟩ := guest_post fits arg loaded.base len gas span run
  obtain ⟨reads, cost, replay⟩ := readonly_transcript run ro
  refine ⟨answer, Nat.le_antisymm upper ?_⟩
  rw [← cost]
  apply transcript_bound span
  intro ys mem size data agree
  have alt := guest_post (s := {s with mem}) (bits := ys) (by omega) arg loaded.base (len.trans size.symm)
    (gas.trans size.symm) data (replay mem agree)
  exact alt.1.symm.trans answer

/-- The compiled guest attains the lower bound on each valid input, compared
with every correct adaptive tree for this public base and length. -/
theorem guest_optimal {owner epoch p bits s}
    (loaded : Loaded (request owner epoch bits) p s) (fits : bits.length < 256) :
    ∃ t c, Steps guestCode 0 s guestCode.length t c ∧ t.regs 4 = 1 ∧
      t.regs 5 = bits.count true ∧ c.get .load = bits.length ∧
      ∀ q : Query, q.Correct p bits.length → c.get .load ≤ (q.run s.mem).2.length := by
  obtain ⟨t, u, c, d, run⟩ := terminates loaded
  obtain ⟨answer, cost⟩ := guest_exact loaded fits run.eval
  refine ⟨t, c, run.eval, ?_, answer, cost, ?_⟩
  · have ok := (contract loaded run).1
    apply Classical.byContradiction
    intro fail
    simp [receipt, fail, request, exact_count bits fits] at ok
  · intro q correct
    rw [cost]
    apply Query.lower_bound correct
    simpa [Span, request, encode] using loaded.own

end FormLang.Sys.KBitset
