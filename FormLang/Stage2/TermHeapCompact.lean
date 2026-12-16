import FormLang.Stage2.TermHeapRows

/-!
# Term denotation through collection and reindexing

Instantiate the existing `TermCompact.Graph.eval` with the five constructors
of `TermKernel.Term`. The `Eval` bridge is proved in both directions, with
actual older-child checks. This avoids any premise that compaction preserves
normality, variable indices or even the meaning of a single root.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

variable {s u : World} {m z : Mem} {p i j g : Nat} {t : Term}

theorem Shape.input (shape : Shape s) (pos : 0 < g) (cap : g ≤ 16384)
    (roots : ∀ j, j < g+g → Ptr s.len (s.mem (root j))) : Input s.mem s.len g := by
  refine ⟨shape.cap,pos,cap,?_,shape.tags,shape.older⟩
  intro j hj
  obtain ⟨i,hi,_,eq⟩ := roots j hj
  exact ⟨i,hi,eq⟩

theorem Shape.move (shape : Shape s) (h : Input s.mem s.len g)
    (graph : Graph s.mem z s.len g m) : Shape ⟨rank z s.len,m⟩ := by
  have after := graph.input h
  refine ⟨after.cap,after.tags,?_,after.older⟩
  intro j hj leaf
  obtain ⟨i,hi,f,rfl⟩ := rank_onto hj
  have eq := graph.rows i ((graph.flags i hi).mp f)
  change (row m (rank z i)).tag < 2 at leaf
  rw [eq,translate] at leaf
  have small : (row s.mem i).tag < 2 := by split at leaf <;> exact leaf
  rw [translate,ite_eq_left small] at eq
  dsimp only
  rw [eq]; exact shape.atom _ hi small

private def atom (tag a : Nat) : Term := if tag = 0 then .sort a else .var a

private def pair (tag : Nat) (a b : Term) : Term :=
  if tag = 2 then .pi a b else if tag = 3 then .lam a b else .app a b

private theorem index_lt (hp : Ptr s.len p) (e : p = addr i) : i < s.len := by
  obtain ⟨j,hj,_,rfl⟩ := hp
  exact addr_inj.mp e ▸ hj

private theorem to_eval (shape : Shape s) (rep : Rep s p t) (e : p = addr i) :
    Eval atom pair s.mem i t := by
  induction rep generalizing i with
  | sort a | var a =>
    cases e
    have lt : (row s.mem i).tag < 2 := by simp [row,a.tag]
    have leaf := Eval.atomAt (atom := atom) (pair := pair) lt
    simpa [atom,row,a.tag,a.a] using leaf
  | pi hp tag _ _ l r | lam hp tag _ _ l r | app hp tag _ _ l r =>
    have hi := index_lt hp e
    cases e
    have big : 2 ≤ (row s.mem i).tag := by change 2 ≤ s.mem _; rw [tag]; decide
    obtain ⟨a,b,ha,hb,ea,eb⟩ := shape.older _ hi big
    have both := Eval.pairAt big ea eb ha hb (l ea) (r eb)
    simpa [pair,row,tag] using both

private theorem of_eval (shape : Shape s) (hi : i < s.len) (e : Eval atom pair s.mem i t) :
    Rep s (addr i) t := by
  induction e with
  | @atomAt i leaf =>
    have hp : Ptr s.len (addr i) := ⟨i,hi,Nat.lt_of_lt_of_le hi shape.cap,rfl⟩
    have zero := (shape.atom i hi leaf).1
    rcases (show (row s.mem i).tag = 0 ∨ (row s.mem i).tag = 1 by omega) with tag|tag
    · rw [tag]; exact .sort ⟨hp,tag,rfl,zero⟩
    · rw [tag]; exact .var ⟨hp,tag,rfl,zero⟩
  | @pairAt i a b x y big ea eb ha hb _ _ l r =>
    have hp : Ptr s.len (addr i) := ⟨i,hi,Nat.lt_of_lt_of_le hi shape.cap,rfl⟩
    have left := l (Nat.lt_trans ha hi)
    have right := r (Nat.lt_trans hb hi)
    rw [← ea] at left
    rw [← eb] at right
    have bound := shape.tags i hi
    rcases (show (row s.mem i).tag = 2 ∨ (row s.mem i).tag = 3 ∨ (row s.mem i).tag = 4 by omega)
      with tag|tag|tag
    · rw [tag]; exact .pi hp tag left right
    · rw [tag]; exact .lam hp tag left right
    · rw [tag]; exact .app hp tag left right

/-- Any live row, not just a global. The two child pointers may coincide. -/
theorem Rep.move (rep : Rep s (addr i) t) (shape : Shape s) (h : Input s.mem s.len g)
    (graph : Graph s.mem z s.len g m) (live : Reach s.mem g i) :
    Rep ⟨rank z s.len,m⟩ (addr (rank z i)) t :=
  of_eval (shape.move h graph) (graph.below h live) (graph.eval h (to_eval shape rep rfl) live)

/-- Recover the same term by reading the new global slot. -/
theorem Rep.global (rep : Rep s (s.mem (root j)) t) (shape : Shape s) (h : Input s.mem s.len g)
    (graph : Graph s.mem z s.len g m) (hj : j < g+g) :
    Rep ⟨rank z s.len,m⟩ (m (root j)) t := by
  obtain ⟨i,_,e⟩ := h.roots j hj
  rw [e] at rep
  rw [graph.global hj e]
  exact rep.move shape h graph (.seed hj e)

/-- Since every pointer can be unfolded, knowing normality and the free
fold for every tree also recovers the local row checks. -/
private theorem recover (shape : Shape s)
    (ok : ∀ ⦃p t⦄, Rep s p t → t.Normal ∧ s.mem (p+5) = t.free) : Heap s := by
  refine ⟨shape,?_,?_⟩
  · intro p hp
    obtain ⟨t,rep⟩ := shape.rep hp
    rw [CacheAt,read,(ok rep).2]
    cases rep with
    | sort a | var a => simp [freeWord,a.tag,a.a,Term.free]
    | pi _ tag a b | lam _ tag a b | app _ tag a b =>
      simp [freeWord,tag,(ok a).2,(ok b).2,Term.free,Nat.max_def]
  · intro p hp app
    obtain ⟨t,rep⟩ := shape.rep hp
    have normal := (ok rep).1
    rw [rep.tag_eq] at app
    cases rep with
    | app _ _ f _ => exact f.notLam.mp normal.2.2
    | sort | var | pi | lam => simp [tag] at app

/-- Surjectivity of live ranks prevents any stale row entering the new
heap. Word 5 is copied, not recomputed, by the compacting path. -/
theorem Heap.move (heap : Heap s) (h : Input s.mem s.len g) (graph : Graph s.mem z s.len g m) :
    Heap ⟨rank z s.len,m⟩ := by
  apply recover (heap.toShape.move h graph)
  intro p t rep
  obtain ⟨j,hj,_,rfl⟩ := rep.ptr
  obtain ⟨i,hi,f,rfl⟩ := rank_onto hj
  have live := (graph.flags i hi).mp f
  obtain ⟨x,old⟩ := heap.stored (p := addr i) ⟨i,hi,Nat.lt_of_lt_of_le hi h.cap,rfl⟩
  rw [rep.unique (old.rep.move heap.toShape h graph live)]
  exact ⟨old.normal,(graph.free live).trans (old.rep.free heap.cached)⟩

structure Preserved (s : World) (g : Nat) (u : World) : Prop where
  heap : Heap u
  memo : Sound Done u
  global : ∀ ⦃j⦄, j < g+g → ∀ t, Rep s (s.mem (root j)) t ↔ Rep u (u.mem (root j)) t

/-- The actual returned heap length and memory after reindex and cold sweep.
No assumption about the incoming cache or about address preservation. -/
theorem collect_preserves {fuel o} (heap : Heap s) (h : Input s.mem s.len g)
    (done : collect s.mem s.len g fuel = some o) : Preserved s g o.world := by
  have post := collected h done
  have after := heap.move h post.graph
  refine ⟨?_,post.fresh Done,?_⟩
  · rw [Output.world,post.heap,count_addr]; exact after
  · intro j hj t
    rw [Output.world,post.heap,count_addr]
    constructor
    · exact fun rep => rep.global heap.toShape h post.graph hj
    · intro rep
      obtain ⟨i,hi,e⟩ := h.roots j hj
      obtain ⟨x,old⟩ := heap.rep (p := s.mem (root j)) ⟨i,hi,Nat.lt_of_lt_of_le hi h.cap,e⟩
      rw [rep.unique (old.global heap.toShape h post.graph hj)]
      exact old

/-- A substitution on the relocated roots, specified using the *pre-GC*
trees. The invocation can allocate, hit and replace cache entries. -/
theorem Preserved.subst {v k r c n x} (post : Preserved s g u) (hi : i < g+g) (hj : j < g+g)
    (body : Rep s (s.mem (root i)) t) (arg : Rep s (s.mem (root j)) x)
    (path : Run k u (.rewrite ⟨u.mem (root i),u.mem (root j),c,n⟩) v r) (fresh : Fresh u v) :
    ∃ y, Refines v r (.subst t x c) y := by
  have a := (post.global hi _).mp body
  have b := (post.global hj _).mp arg
  have cache := post.heap.cached_after (path.erase post.memo).toOld fresh
  exact (run path post.memo cache (.subst ⟨a,a.normal post.heap.safe⟩ ⟨b,b.normal post.heap.safe⟩)).2

end FormLang.Stage2.TermHeap
