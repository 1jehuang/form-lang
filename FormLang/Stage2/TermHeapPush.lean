import FormLang.Stage2.TermHeapLayout

/-!
# Push a term and then its type

The first `result` loads the action continuation from RAM. The next job
uses the memory *after* overwriting the operand's first word. This matters
in particular for `with_result_type`, where `[sp]` is still the function's
type and `[sp+1]` the argument. The returned second tag is proved zero.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermKernel

/-- Values of the preserved registers needed at an action continuation.
Unused registers for a particular tag can be arbitrary. -/
structure Cont where
  code : Nat
  ctx : Nat
  arg : Nat
  lift : Nat

/-- `p` is the original stack destination. `sp` has just been incremented. -/
def Cont.resume (c : Cont) (p tag : Nat) (m : Mem) : Option Job :=
  let sp := p+1
  match tag with
  | 1 => some (.intern ⟨0,c.arg,0⟩)
  | 2 => some (.rewrite ⟨m (localSlot c.ctx c.arg+1),0,0,c.arg⟩)
  | 3 => some (.intern ⟨2,m (c.ctx+1),m sp⟩)
  | 4 => some (.rewrite ⟨m (m sp+2),m (sp+1),0,c.lift⟩)
  | _ => none

/-- Two returning calls. No assumption that the dispatch word survives a
nested miss or that the second request matches the expected type job. -/
inductive Push (s : World) (p : Nat) (c : Cont) (j : Job) : World → Nat → Prop where
  | both {t u : World} {a b i l h} :
      Call 1600001 (put s 1600000 c.code) j t a l →
      c.resume p (TermMemo.dispatch t.mem 1600001) (put t p a).mem = some i →
      Call 1600001 (put (put t p a) 1600000 0) i u b h →
      Push s p c j (put u (p+1) b) (l+h)

def Resumes (s : World) (p : Nat) (c : Cont) (i : Job) :=
  ∀ ⦃t : World⦄, Old s t → (∀ a, Low a → a ≠ p → t.mem a = s.mem a) →
    c.resume p c.code t.mem = some i

structure Pushed (s u : World) (p : Nat) (j i : Job) (d : Nat) : Prop
    extends Writes s u p (p+2) d where
  term : AtDepth u d j (u.mem p)
  type : AtDepth u d i (u.mem (p+1))
  stop : TermMemo.dispatch u.mem 1600001 = 0

def put2 (s : World) (p x y : Nat) := put (put s p x) (p+1) y

def put3Low (s : World) (p x y z : Nat) := put (put2 s p x y) (p+2) z

variable {s t u : World} {j i : Job} {p tag d k r : Nat} {c : Cont}

private structure Invoked (s t : World) (tag : Nat) (j : Job) (r d : Nat) : Prop
    extends Old s t where
  ready : Ready t d
  low : LowSame s t
  result : Budget t d j r
  ret : TermMemo.dispatch t.mem 1600001 = tag

private theorem invoke (call : Call 1600001 (put s 1600000 tag) j t r k) (ready : Ready s d)
    (args : Admissible s.len j) : Invoked s t tag j r (d+k) := by
  have post := call.returns (ready.put (.inr rfl) tag) args (by decide) (by decide)
  refine ⟨(put_old s tag (by decide : 1600000 < 2600000)).trans post.toOld,post.ready,?_,post.result,?_⟩
  · intro a ha
    exact (post.low a ha).trans (ite_eq_right (by unfold Low at ha; omega))
  · exact post.keeps 1600000 (by decide) (by decide)

/-- Both returned words compute their specified *entry* requests at the
same kernel depth. This depth counts work across all preceding actions. -/
theorem Push.returns (path : Push s p c j u k) (ready : Ready s d)
    (lo : 100000 ≤ p) (hi : p ≤ 524282) (args : Admissible s.len j)
    (next : Admissible s.len i) (resumeAt : Resumes s p c i) : Pushed s u p j i (d+k) := by
  cases path with
  | @both t v a b other l h call resume second =>
    have one := invoke call ready args
    have grow := one.toOld.trans (put_old t a (show p < 2600000 by omega))
    have same (q) (low : Low q) (diff : q ≠ p) : (put t p a).mem q = s.mem q :=
      (ite_eq_right diff).trans (one.low q low)
    rw [one.ret,resumeAt grow same] at resume
    cases resume
    have two := invoke second (one.ready.put (.inl (.inr (by omega))) a) (next.mono grow.grow)
    have last := put_old v b (show p+1 < 2600000 by omega)
    have done := two.ready.put (.inl (.inr (show 100000 ≤ p+1 ∧ p+1 < 1600000 by omega))) b
    rw [← Nat.add_assoc]
    refine ⟨⟨(grow.trans two.toOld).trans last,done,?_⟩,?_,?_,?_⟩
    · intro q low ne
      exact (ite_eq_right (by omega : q ≠ p+1)).trans
        ((two.low q low).trans (same q low (by omega)))
    · have eq : (put v (p+1) b).mem p = a :=
        (ite_eq_right (by omega : p ≠ p+1)).trans
          ((two.low p (.inr (by omega))).trans (ite_eq_left rfl))
      rw [eq]
      exact ((one.result.old ((put_old t a (by omega)).trans (two.toOld.trans last))).weaken
        (Nat.le_add_right _ h)).computes done.heap.cached
    · rw [show (put v (p+1) b).mem (p+1) = b from ite_eq_left rfl]
      exact (two.result.old last).computes done.heap.cached
    · exact (ite_eq_right (by omega : 1600000 ≠ p+1)).trans two.ret

theorem put2_writes (ready : Ready s d) (l : Low p) (r : Low (p+1)) (x y) :
    Writes s (put2 s p x y) p (p+2) d := by
  have lt : p+1 < 2600000 := by unfold Low at r; omega
  exact ⟨(put_old s x (by omega : p < 2600000)).trans (put_old _ y lt),
    (ready.put (.inl l) x).put (.inl r) y,
    fun q _ _ => (ite_eq_right (by omega : q ≠ p+1)).trans (ite_eq_right (by omega : q ≠ p))⟩

theorem put3Low_writes (ready : Ready s d) (lo : 50000 ≤ p) (hi : p < 74576) (x y z) :
    Writes s (put3Low s p x y z) p (p+3) d := by
  have pair := put2_writes ready (.inl (show 9902 ≤ p ∧ p < 75000 by omega)) (.inl (by omega)) x y
  exact ⟨pair.toOld.trans (put_old _ z (by omega : p+2 < 2600000)),
    pair.ready.put (.inl (.inl (by omega))) z,
    fun q low _ => (ite_eq_right (by omega : q ≠ p+2)).trans (pair.frame q low (by omega))⟩

theorem put2_cells {e : Entry} {x y : Nat} (w : Writes s (put2 s p x y) p (p+2) d)
    (a : Rep s x e.term) (b : Rep s y e.type) : Cells (put2 s p x y) p e := by
  constructor
  · rw [show (put2 s p x y).mem p = x from
      (ite_eq_right (by omega : p ≠ p+1)).trans (ite_eq_left rfl)]
    exact a.old w.toOld
  · rw [show (put2 s p x y).mem (p+1) = y from ite_eq_left rfl]
    exact b.old w.toOld

end FormLang.Stage2.TermHeap
