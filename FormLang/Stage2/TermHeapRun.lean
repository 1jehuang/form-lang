import FormLang.Stage2.TermHeapRewrite

/-!
# Memoized calls on a growing heap

`TermMemo.Run.erase` establishes progress and removes all hits, under the
usual sound-memo invariant. `TermCompact.History` discharges this invariant
even with arbitrary many allocation and collection boundaries. `Fresh` is a
local obligation for *new* rows only. No old-row equation is assumed after
execution, and no semantic assumption is imposed on an individual cache hit.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

variable {s u : World} {j : Job} {op : Op} {p r k : Nat} {t : Term}

/-- The interner must initialize word 5. The bare `Row` premise of `Run.store`
places no constraint on that word. No allocation means no obligation. -/
def Fresh (s u : World) := ∀ ⦃p⦄, Ptr u.len p → ¬Ptr s.len p → CacheAt u.mem p

theorem Fresh.same (size : u.len = s.len) : Fresh s u :=
  fun _ hp new => False.elim (new (hp.mono (Nat.le_of_eq size)))

private theorem Rep.cache_old (h : Rep s p t) (cache : Cached s) (grow : Old s u) :
    CacheAt u.mem p := by
  have prev := cache h.ptr
  unfold CacheAt read at prev ⊢
  rw [grow.same _ h.ptr 5 (by decide), grow.tag h.ptr,
    grow.same _ h.ptr 1 (by decide), grow.same _ h.ptr 2 (by decide)]
  cases h with
  | sort row | var row => simpa [freeWord, row.tag] using prev
  | pi _ _ l r | lam _ _ l r | app _ _ l r =>
    unfold freeWord
    dsimp only
    rw [grow.same _ l.ptr 5 (by decide), grow.same _ r.ptr 5 (by decide)]
    exact prev

theorem Heap.cached_after (heap : Heap s) (grow : Old s u) (fresh : Fresh s u) : Cached u := by
  intro p hp
  by_cases old : Ptr s.len p
  · obtain ⟨_,h⟩ := heap.rep old
    exact h.cache_old heap.cached grow
  · exact fresh hp old

/-- The erased derivation entails ordinary beta reduction, a normal tree
at the actual returned pointer, and agreement with *every* successful depth. -/
theorem derives (d : Derives s j r) (cache : Cached s) (req : Request s j op) :
    ∃ y, Refines s r op y := (computes d cache req).refines req cache

/-- General returning-call refinement. The request is about the *entry*
heap. It need not assume any denotation for pointers allocated en route. -/
theorem run (path : Run k s j u r) (memo : Sound Done s) (cache : Cached u)
    (req : Request s j op) : Post k s j u r ∧ ∃ y, Refines u r op y := by
  have post := path.erase memo
  exact ⟨post,derives post.result cache (req.old post.toOld)⟩

/-- Entry conditions phrased solely as row, address, key and local store
checks plus a finite path. In particular neither the decoded operation nor
the output tree nor any success of a kernel computation is an input. -/
theorem valid_run (path : Run k s j u r) (history : History s) (heap : Heap s)
    (ok : Admissible s.len j) (fresh : Fresh s u) :
    Post k s j u r ∧ Cached u ∧ ∃ op y, Request s j op ∧ Refines u r op y := by
  have post := path.erase history.sound
  have cache := heap.cached_after post.toOld fresh
  obtain ⟨op,req⟩ := heap.request ok
  obtain ⟨y,h⟩ := derives post.result cache (req.old post.toOld)
  exact ⟨post,cache,op,y,req,h⟩

/-- A hit is a genuine normalized computation in the *current* heap, even
if the address has previously been relocated or its slot has collided. -/
theorem hit {key} (history : History s) (cache : Cached s)
    (ptr : Ptr s.len key.node) (found : lookup s.mem key = some r)
    (req : Request s (.rewrite key) op) : ∃ y, Refines s r op y :=
  derives (history.hit ptr found).2.2 cache req

/-- Independent of any history before the freshly cleared table. -/
theorem from_cold {n m} (path : Run k ⟨n,cold m⟩ j u r) (cache : Cached u)
    (req : Request ⟨n,m⟩ j op) : ∃ y, Refines u r op y := by
  have old : Old ⟨n,m⟩ ⟨n,cold m⟩ := .below fun _ h => cold_frame _ (by omega)
  exact (run path (.cold ..) cache (req.old old)).2

end FormLang.Stage2.TermHeap
