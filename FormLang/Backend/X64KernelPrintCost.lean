import FormLang.Backend.X64KernelPrint

/-!
# A tight bound for a real supervisor routine, not a runtime certificate

Fix a pointer and the task of printing every possible NUL-terminated string
there as debugcon records. A rival can adapt its byte probes to earlier
answers. Its output may not depend on unobserved memory (in particular, no
free length, cached answer, wider read counted as one byte, or view into the
caller). No memory safety assumption is made about rivals. The objective is
number of input-byte probes, not stack operations, instructions or cycles.
-/
namespace FormLang.Backend.KernelPrint

structure Rival (p : Nat) where
  reads : Memory → List Nat
  port : Memory → List UInt8
  depends : ∀ (m m' : Memory), (∀ a ∈ reads m, m' a = m a) → port m' = port m
  correct : ∀ (m : Memory) (xs : List UInt8), p + xs.length < 2^64 → Literal m p xs →
    port m = xs.flatMap packet

private theorem records (xs : List UInt8) : (xs.flatMap packet).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      show (packet b).length = 4 by rfl]; omega

private theorem distinguish {m m' p xs ys} (r : Rival p)
    (bound : p + xs.length < 2^64) (bound' : p + ys.length < 2^64)
    (h : Literal m p xs) (h' : Literal m' p ys) (diff : xs.length ≠ ys.length)
    (same : ∀ a ∈ r.reads m, m' a = m a) : False := by
  have eq := congrArg List.length (r.depends m m' same)
  rw [r.correct _ _ bound h, r.correct _ _ bound' h', records, records] at eq
  omega

private def truncate (m : Memory) (a : Nat) : Memory := fun j => if j = a then some 0 else m j

private theorem shorter {m p xs} (h : Literal m p xs) (i : Nat) (hi : i < xs.length) :
    Literal (truncate m (p+i)) p (xs.take i) := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons b tail ih =>
    cases i with
    | zero => simp [Literal, truncate]
    | succ i =>
      obtain ⟨read,nz,rest⟩ := h
      rw [List.take_succ_cons, Literal]
      refine ⟨by simp [truncate, read], nz, ?_⟩
      rw [show p + i.succ = p+1+i by omega]
      exact ih rest i (by simpa using hi)

/-- A rival must inspect every payload byte: the first unobserved one
could instead terminate a strictly shorter string. -/
theorem must_read {m p xs} (r : Rival p) (h : Literal m p xs) (bound : p + xs.length < 2^64)
    {a} (lo : p ≤ a) (hi : a < p + xs.length) : a ∈ r.reads m := by
  by_cases missed : a ∈ r.reads m
  · exact missed
  exfalso
  have cut := shorter h (a-p) (by omega)
  rw [Nat.add_sub_of_le lo] at cut
  apply distinguish r bound _ h cut
  · rw [List.length_take]; omega
  · intro j seen
    have ne : j ≠ a := by rintro rfl; contradiction
    simp [truncate, ne]
  · rw [List.length_take]; omega

private def extend (m : Memory) (a : Nat) : Memory := fun j =>
  if j = a then some 1 else if j = a + 1 then some 0 else m j

private theorem longer {p m xs} (h : Literal m p xs) :
    Literal (extend m (p + xs.length)) p (xs ++ [1]) := by
  induction xs generalizing p with
  | nil => simp [Literal, extend]
  | cons b tail ih =>
    obtain ⟨read,nz,rest⟩ := h
    rw [List.cons_append, Literal, List.length_cons]
    refine ⟨by simp [extend, read]; omega, nz, ?_⟩
    rw [show p + (tail.length + 1) = p+1+tail.length by omega]
    exact ih rest

/-- Even an unsafe competitor must make one further observation. It might
read *past* the terminator, so do not assume that it reads the NUL itself. -/
theorem one_more {m p xs} (r : Rival p) (h : Literal m p xs)
    (room : p + xs.length + 1 < 2^64) :
    p + xs.length ∈ r.reads m ∨ p + xs.length + 1 ∈ r.reads m := by
  by_cases seen : p + xs.length ∈ r.reads m
  · exact Or.inl seen
  right
  by_cases skipped : p + xs.length + 1 ∈ r.reads m
  · exact skipped
  exfalso
  apply distinguish r (by omega) _ h (longer h)
  · simp
  · intro j hj
    have n : j ≠ p + xs.length := by rintro rfl; contradiction
    have n' : j ≠ p + xs.length + 1 := by rintro rfl; contradiction
    simp [extend,n,n']
  · simpa [Nat.add_assoc] using room

/-- The lower bound is per input, not merely worst-case. -/
theorem lower {p xs m} (r : Rival p) (h : Literal m p xs) (room : p + xs.length + 1 < 2^64) :
    xs.length + 1 ≤ (r.reads m).length := by
  have extra : ∃ a ∈ r.reads m, p + xs.length ≤ a := by
    rcases one_more r h room with hit | hit
    · exact ⟨_,hit,Nat.le_refl _⟩
    · exact ⟨_,hit,Nat.le_succ _⟩
  obtain ⟨a,hit,hi⟩ := extra
  have unique : (a :: List.range' p xs.length).Nodup := by
    rw [List.nodup_cons, List.mem_range'_1]
    exact ⟨fun h => Nat.not_lt.mpr hi h.2, List.nodup_range'⟩
  have subset : a :: List.range' p xs.length ⊆ r.reads m := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | inRange
    · exact hit
    obtain ⟨lo,lt⟩ := List.mem_range'_1.mp inRange
    exact must_read r h (by omega) lo lt
  simpa using unique.length_le_of_subset subset

/-- Total reference strategy for all memories, not just terminated inputs.
Stop on the first inaccessible byte or at the end of the address space. -/
def inspect (m : Memory) (p : Nat) : Nat → List Nat × List UInt8
  | 0 => ([], [])
  | k+1 =>
    match m p with
    | none => ([p], [])
    | some b => if b = 0 then ([p], []) else
      let tail := inspect m (p+1) k
      (p :: tail.1, packet b ++ tail.2)

private theorem depends (m m' : Memory) (p k : Nat)
    (same : ∀ a ∈ (inspect m p k).1, m' a = m a) :
    (inspect m' p k).2 = (inspect m p k).2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have first := same p (by rw [inspect]; split <;> simp <;> split <;> simp)
    rw [inspect, inspect, first]
    cases found : m p with
    | none => rfl
    | some b =>
      by_cases last : b = 0
      · simp [last]
      have tail := ih (p+1) (by
        intro a ha
        apply same
        rw [inspect]
        simp [found, last, ha])
      simp [last, tail]

theorem inspect_exact {m p xs} (h : Literal m p xs) (k : Nat) (hk : xs.length < k) :
    inspect m p k = (List.range' p (xs.length+1), xs.flatMap packet) := by
  induction xs generalizing p k with
  | nil =>
    cases k with
    | zero => omega
    | succ => change m p = some 0 at h; rw [inspect, h]; rfl
  | cons b xs ih =>
    obtain ⟨read,nz,rest⟩ := h
    cases k with
    | zero => omega
    | succ k =>
      rw [List.length_cons] at hk
      rw [inspect, read, List.length_cons, List.range'_succ, List.flatMap_cons]
      simp [nz, ih rest k (by omega)]

/-- The comparison class is inhabited. Its reference strategy has exactly
the same observable data trace as the linked code on every valid input. -/
def reference (p : Nat) : Rival p where
  reads m := (inspect m p (2^64-p)).1
  port m := (inspect m p (2^64-p)).2
  depends m m' := depends m m' p _
  correct _ _ bounds h := congrArg Prod.snd (inspect_exact h _ (by omega))

/-- Observations and prefix obligations for a complete invocation. -/
def Contract (image : ByteArray) (m : Memory) (s : State) (xs : List UInt8) : Prop :=
    let start := {s with pc := puts, sp := 32, reads := [], port := []}
    let cost := 23 * xs.length + 14
    (∃ t, fileRun image m cost start = some t ∧ t.pc = s.back ∧ t.sp = 40 ∧ t.bp = s.bp ∧
      t.ax = 0 ∧ t.port.reverse = xs.flatMap packet ∧ t.reads.length = xs.length + 1 ∧
      ∀ r : Rival s.di, t.reads.length ≤ (r.reads m).length) ∧
    ∀ j ≤ cost, ∃ u, fileRun image m j start = some u ∧
      ∀ a ∈ u.reads, s.di ≤ a ∧ a ≤ s.di + xs.length ∧ ∃ b, m a = some b

/-- Combined file, safety and lower-bound contract. The extra address is
only needed for the alternative input, never read by the candidate. -/
theorem linked {image : ByteArray} (accepted : admit image = true) (m : Memory) (s : State)
    (xs : List UInt8) (room : s.di + xs.length + 1 < 2^64) (h : Literal m s.di xs) :
    Contract image m s xs := by
  unfold Contract
  intro start cost
  have limit : s.di + xs.length < 2^64 := by omega
  constructor
  · obtain ⟨t, hrun, post⟩ := execute m {s with reads := [], port := []} xs limit h
    have len : t.reads.length = xs.length + 1 := by simp [post.addresses]
    rw [fileRun_eq accepted]
    exact ⟨t,hrun,post.ret,post.stack,post.restored,post.zero,by simp [post.bytes],len,
      fun r => len ▸ lower r h room⟩
  · intro j le
    rw [fileRun_eq accepted]
    exact prefix_safe m {s with port := []} xs limit h j le

end FormLang.Backend.KernelPrint
