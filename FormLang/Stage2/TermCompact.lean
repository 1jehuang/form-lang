import FormLang.Stage2.TermCompactIndex
import FormLang.Stage2.TermMemoRun

/-!
# Collection boundary through reindexing, `cold` and the next query

The model starts at the single collection site after committing both global
words and assumes no other outstanding roots. `collect_spec` covers all
physical scans, fail-stop guards, hash links, variable clear, memo reset and
fuel subtraction there. It does not assert that arbitrary prefixes reach
such a boundary. The final induction applies to any number of boundaries,
allocations and completed calls without preserving old addresses across GC.
-/
namespace FormLang.Stage2.TermCompact
open TermMemo

variable {m z t : Mem} {n g i j k p fuel : Nat}

theorem Indexed.cold (b : Indexed m n n t) (cap : n ≤ capacity) : Indexed m n n (cold t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have eq : row (TermMemo.cold t) i = row t i := by
      ext <;> apply cold_frame <;> unfold addr <;> omega
    exact eq.trans (b.data i hi)
  · intro a lo hi; rw [cold_frame _ (by omega), b.low _ lo hi]
  · intro p hp
    have := hp.bounds cap
    rw [cold_frame _ (by omega), b.heads p hp]
  · intro i hi; rw [cold_frame _ (by unfold link addr; omega), b.links i hi]
  · intro i hi lt; rw [cold_frame _ (by omega), b.vars i hi lt]

private theorem Indexed.newest_eq (b : Indexed m n n t) (p) (k : Nat) (le : k ≤ n) :
    newest t p k = newest m p k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [newest, newest, b.data k le, ih (by omega)]

/-- Interpret the new chains directly on the output heap. -/
theorem Indexed.output (b : Indexed m n n t) : Indexed t n n t := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, b.vars⟩
  · intro p hp; rw [b.heads _ hp, b.newest_eq _ _ (Nat.le_refl _)]
  · intro i hi; rw [b.links i hi, b.data _ hi, b.newest_eq _ _ (Nat.le_of_lt hi)]

theorem Graph.indexed {u} (d : Graph m z n g t) (h : Input m n g)
    (b : Indexed t (rank z n) (rank z n) u) : Graph m z n g u := by
  refine ⟨d.flags, ?_, ?_, ?_⟩
  · intro i r; rw [b.data _ (d.below h r), d.rows _ r]
  · intro j hj
    have := root_range h.globals hj
    rw [b.low _ (by omega) (by omega), d.roots _ hj]
  · rw [b.low _ (by decide) (by decide), d.watermark]

def count (p : Nat) := (p-2600000)/6

theorem count_addr (i) : count (addr i) = i := by
  unfold count addr; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

structure Output where
  mem : Mem
  heap : Nat
  slots : Nat
  fuel : Nat

def Output.world (o : Output) : World := ⟨count o.heap, o.mem⟩

private def complete (t : Mem) (heap len fuel : Nat) : Output :=
  let (u,slots) := reindex t len
  ⟨cold u,heap,slots,fuel⟩

/-- `count` extracts the iteration count from the actual returned heap
pointer. No computed rank is used in this function. -/
def collect (m : Mem) (n g fuel : Nat) : Option Output := do
  let charge := addr n - 2600000
  if fuel < charge then none else
  let (t,heap) ← compact m n g
  return complete t heap (count heap) (fuel-charge)

structure Collected (m z : Mem) (n g fuel : Nat) (o : Output) : Prop where
  heap : o.heap = addr (rank z n)
  slots : o.slots = min (rank z n) 25000
  charge : o.fuel + 6*n = fuel
  graph : Graph m z n g o.mem
  index : Indexed o.mem (rank z n) (rank z n) o.mem
  empty : ∀ x : Key, Ptr capacity x.node → lookup o.mem x = none

private theorem complete_eq {t len} (paid : 6*n ≤ fuel)
    (run : compact m n g = some (t, addr len)) :
    collect m n g fuel = some (complete t (addr len) len (fuel-6*n)) := by
  have charge : addr n - 2600000 = 6*n := Nat.add_sub_cancel_left _ _
  simp [collect, charge, Nat.not_lt_of_ge paid, run, count_addr]

/-- All admitted calls succeed. In particular, the root and child bounds
checks are not postulated. Inadequate fuel is rejected before mutation. -/
theorem collect_spec (h : Input m n g) (paid : 6*n ≤ fuel) :
    ∃ o, collect m n g fuel = some o ∧ Collected m (mark m n g) n g fuel o := by
  obtain ⟨t, compacted, graph⟩ := compact_spec h
  have input := graph.input h
  obtain ⟨rebuilt, slots⟩ := reindex_spec input (Nat.le_refl _)
  have indexed := rebuilt.cold input.cap
  exact ⟨_, complete_eq paid compacted, rfl, slots, Nat.sub_add_cancel paid,
    graph.indexed h indexed, indexed.output, fun _ hp => cold_empty _ hp⟩

theorem collect_reject (fuelLow : fuel < 6*n) : collect m n g fuel = none := by
  simp [collect, show addr n - 2600000 = 6*n from Nat.add_sub_cancel_left _ _, fuelLow]

theorem collect_iff (h : Input m n g) : (∃ o, collect m n g fuel = some o) ↔ 6*n ≤ fuel := by
  constructor
  · rintro ⟨o, run⟩
    by_cases under : fuel < 6*n
    · rw [collect_reject under] at run; contradiction
    · omega
  · intro paid
    obtain ⟨o, run, _⟩ := collect_spec h paid
    exact ⟨o, run⟩

theorem collected {o} (h : Input m n g) (run : collect m n g fuel = some o) :
    Collected m (mark m n g) n g fuel o := by
  obtain ⟨_, r, post⟩ := collect_spec h ((collect_iff h).mp ⟨o, run⟩)
  rw [run, Option.some.injEq] at r
  exact r.symm ▸ post

theorem Collected.bounds {o} (post : Collected m z n g fuel o) (h : Input m n g) :
    0 < count o.heap ∧ count o.heap ≤ n ∧ o.heap ≤ 16600004 ∧
    o.mem 9902 = o.heap + 3600000 ∧ o.mem 9902 < 2^64 := by
  have pos := (post.graph.input h).pos
  have cap := h.cap
  have bound := rank_bound z n
  rw [post.heap, count_addr, post.graph.watermark]
  unfold addr; unfold capacity at cap; omega

/-- At cold start there is no need for stability or any property of the
previous completion relation, even with immediate numeric pointer reuse. -/
theorem Collected.fresh {o} (post : Collected m z n g fuel o) (R : Completion) : Sound R o.world := by
  intro x r hp hit
  change lookup o.mem x = some r at hit
  rw [post.empty x hp] at hit
  contradiction

/-- Even if all old addresses change meaning, a hit after an arbitrary
sequence of returning calls is justified in the *current* heap. `other`
models code outside rewrite that may extend the immutable heap. -/
inductive History : World → Prop where
  | start (m : Mem) : History ⟨0, cold m⟩
  | other {s t : World} {k : Nat} : History s → Other k s t → History t
  | call {s t : World} {k r : Nat} {j : Job} : History s → Run k s j t r → History t
  | reset {s : World} {o : Output} {g fuel : Nat} : History s → Input s.mem s.len g →
      collect s.mem s.len g fuel = some o → History o.world

theorem History.sound {s} (history : History s) : Sound Done s := by
  induction history with
  | start => exact .cold ..
  | other _ work ih => exact ih.other done_stable work
  | call _ run ih => exact (run.erase ih).cache
  | reset _ h run _ => exact (collected h run).fresh Done

theorem History.hit {s x r} (history : History s) (p : Ptr s.len x.node)
    (hit : lookup s.mem x = some r) :
    Key.Valid x s.len ∧ Ptr s.len r ∧ Derives s (.rewrite x) r := history.sound.hit p hit

end FormLang.Stage2.TermCompact
