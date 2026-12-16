import FormLang.Stage2.TermHeapCheck
import FormLang.Stage2.TermHeapCompact

/-!
# The actual collection point

Both words for every committed declaration are live roots. Derive the
collector input from the physical layout, not from an assumed root map.
Also prove preservation of the entire action window through each scan.
The post-collection layout holds at elapsed time zero: not even the old
memo's height bound is needed to justify any subsequent hit.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel Isa

variable {m t v : Mem} {p a n g j fuel d : Nat} {s u : World} {ds : List Decl} {o : Output}

private theorem relocate_input (lo : 524288 ≤ a) (lim : j ≤ 32768)
    (run : relocate t p j = some v) : v a = t a := by
  induction j generalizing v with
  | zero =>
    rw [relocate] at run
    cases run; exact ite_eq_right (by omega)
  | succ j ih =>
    rw [relocate] at run
    obtain ⟨z,start,done⟩ := Option.bind_eq_some_iff.mp run
    simp only [relocateOne] at done
    split at done <;> try contradiction
    split at done <;> try contradiction
    cases done
    rw [upd,ite_eq_right (by unfold root; omega)]
    exact ih (by omega) start

private theorem compact_input (h : Input m n g) (run : compact m n g = some (t,p))
    (lo : 524288 ≤ a) (hi : a < 1600000) : t a = m a := by
  obtain ⟨z,go,moving⟩ := move_spec h (Nat.le_refl _)
  simp only [compact,go,Option.bind_eq_bind,Option.bind_some] at run
  obtain ⟨v,done,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact (relocate_input lo (by have := h.globals; omega) done).trans (moving.low _ (by omega))

private theorem install_input (h : Bank n p) (cap : n ≤ capacity) (lo : 524288 ≤ a)
    (hi : a < 1600000) : (install t n p (min n 25000)).1 a = t a := by
  have := h.bounds cap
  have ne : a ≠ p := by omega
  have var : a ≠ 75000+min n 25000 := by omega
  unfold install addr
  dsimp only
  split <;> simp only [upd,ite_eq_right ne,ite_eq_right var] <;> grind

private theorem reindex_input (h : Input m n g) (le : j ≤ n)
    (lo : 524288 ≤ a) (hi : a < 1600000) : (reindex m j).1 a = m a := by
  induction j with
  | zero => simp only [reindex,upd]; grind
  | succ j ih =>
    obtain ⟨idx,slots⟩ := reindex_spec h (Nat.le_of_lt le)
    rw [reindex]
    dsimp only
    rw [slots,idx.data j le,install_input (h.bank le) (by have := h.cap; omega) lo hi]
    exact ih (Nat.le_of_lt le)

theorem collect_input (h : Input s.mem s.len g)
    (done : collect s.mem s.len g fuel = some o) : InputSame s o.world := by
  obtain ⟨t,go,graph⟩ := compact_spec h
  have next := graph.input h
  intro a lo hi
  have paid := (collect_iff h).mp ⟨o,done⟩
  have charge : addr s.len - 2600000 = 6*s.len := Nat.add_sub_cancel_left _ _
  simp only [collect,charge,ite_eq_right (Nat.not_lt_of_ge paid),go,Option.bind_eq_bind,
    Option.bind_some,count_addr] at done
  let len := rank (mark s.mem s.len g) s.len
  let values := reindex t len
  change some (Output.mk (cold values.1) (addr len) values.2 (fuel-6*s.len)) = some o at done
  cases done
  simp only [Output.world]
  rw [cold_frame _ (by omega),reindex_input next (Nat.le_refl _) lo hi]
  exact compact_input h go lo hi

/-- Convert a physical root word number into its declaration and field. -/
theorem Globals.root_ptr (table : Globals s ds) (lt : j < ds.length+ds.length) :
    Ptr s.len (s.mem (root j)) := by
  have valid : j/2 < ds.length := by omega
  have pair := table (List.getElem?_eq_getElem valid)
  rcases (show j = j/2+j/2 ∨ j = j/2+j/2+1 by omega) with e|e
  · rw [e]; exact pair.term.ptr
  · rw [e]; exact pair.type.ptr

theorem Layout.input (h : Layout s ⟨ds,[],[]⟩ d) (pos : 0 < ds.length) :
    Input s.mem s.len ds.length :=
  h.ready.heap.toShape.input pos h.globalCap (fun _ hj => h.globals.root_ptr hj)

theorem Globals.move (table : Globals s ds) (post : Preserved s ds.length u) :
    Globals u ds := by
  intro i d hit
  have pair := table hit
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  exact ⟨(post.global (j := i+i) (by omega) _).mp pair.term,
    (post.global (j := i+i+1) (by omega) _).mp pair.type⟩

structure Reset (s : World) (ds : List Decl) (fuel : Nat) (o : Output) : Prop where
  layout : Layout o.world ⟨ds,[],[]⟩ 0
  window : InputSame s o.world
  preserved : Preserved s ds.length o.world
  collected : Collected s.mem (mark s.mem s.len ds.length) s.len ds.length fuel o

/-- The returned slot cursor, watermark, charged fuel, empty cache (even
for future keys), rebuilt chains and decoded global table, all at once. -/
theorem Layout.reset (h : Layout s ⟨ds,[],[]⟩ d) (pos : 0 < ds.length)
    (done : collect s.mem s.len ds.length fuel = some o) : Reset s ds fuel o := by
  have inp := h.input pos
  have move := collect_preserves h.ready.heap inp done
  have post := collected inp done
  have indexed : Indexed o.world.mem o.world.len o.world.len o.world.mem := by
    rw [Output.world,post.heap,count_addr]; exact post.index
  have ready : Ready o.world 0 :=
    ⟨move.heap,Chains.after_reindex move.heap.cap indexed,post.fresh _⟩
  exact ⟨⟨ready,h.globalCap,h.depth,h.space,h.globals.move move,trivial,trivial⟩,
    collect_input inp done,move,post⟩

/-- No returned-collection premise is needed given the actual charge. -/
theorem Layout.collect_paid (h : Layout s ⟨ds,[],[]⟩ d) (pos : 0 < ds.length)
    (paid : 6*s.len ≤ fuel) :
    ∃ o, collect s.mem s.len ds.length fuel = some o ∧ Reset s ds fuel o := by
  obtain ⟨o,run,_⟩ := collect_spec (h.input pos) paid
  exact ⟨o,run,h.reset pos run⟩

end FormLang.Stage2.TermHeap
