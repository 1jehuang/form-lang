import FormLang.Stage2.TermHeapJob

/-!
# Charging for an expanded memo derivation

`Budget` refines `TermMemo.Derives` with a height upper bound, *not* a
bound on the number of nodes of the expanded tree. A returning memo hit
can reuse a very large tree. Its height is bounded by the charges since
frame entry, not just by the work done by the query that hit the memo.
All the rules here are syntactic: no decoder, normality or kernel run.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo

inductive Budget (s : World) : Nat → Job → Nat → Prop where
  | ret {j lift r d} : Job.valid s.len j → route s.mem lift j = .ret r → Ptr s.len r →
      Budget s (d+1) j r
  | tail {j j' lift r d} : Job.valid s.len j → route s.mem lift j = .tail j' →
      Budget s d j' r → Budget s (d+1) j r
  | store {tr lift r d} : Job.valid s.len (.intern tr) → route s.mem lift (.intern tr) = .store →
      Row s tr r → Budget s (d+1) (.intern tr) r
  | pair {x lift a b r d} : Key.Valid x s.len → route s.mem lift (.rewrite x) = .memo →
      Budget s d (leftJob s.mem x) a → Budget s d (rightJob s.mem x) b →
      Budget s d (assemble s.mem x a b) r → Budget s (d+1) (.rewrite x) r
  | weaken {j r d e} : Budget s d j r → d ≤ e → Budget s e j r

variable {s u : World} {j : Job} {r d e : Nat}

theorem Budget.erase (h : Budget s d j r) : Derives s j r := by
  induction h with
  | ret ok via ptr => exact .ret ok via ptr
  | store ok via row => exact .store ok via row
  | tail ok via _ ih => exact .tail ok via ih
  | pair ok via _ _ _ l q i => exact .pair ok via l q i
  | weaken _ _ ih => exact ih

theorem Budget.exists_of_derives (h : Derives s j r) : ∃ d, Budget s d j r := by
  induction h with
  | ret ok via ptr => exact ⟨1,.ret ok via ptr⟩
  | store ok via row => exact ⟨1,.store ok via row⟩
  | tail ok via _ ih =>
    obtain ⟨k,b⟩ := ih
    exact ⟨k+1,.tail ok via b⟩
  | pair ok via _ _ _ l q i =>
    obtain ⟨p,hp⟩ := l
    obtain ⟨t,ht⟩ := q
    obtain ⟨v,hv⟩ := i
    exact ⟨max (max p t) v + 1,.pair ok via (hp.weaken (by omega)) (ht.weaken (by omega))
      (hv.weaken (by omega))⟩

theorem Budget.pair_old {x lift a b} (old : Old s u) (valid : Key.Valid x s.len)
    (branch : route s.mem lift (.rewrite x) = .memo)
    (l : Budget u d (leftJob s.mem x) a) (q : Budget u d (rightJob s.mem x) b)
    (i : Budget u d (assemble s.mem x a b) r) : Budget u (d+1) (.rewrite x) r := by
  refine .pair (a := a) (b := b) (valid.mono old.grow)
    ((old.route (j := .rewrite x) valid lift).trans branch) ?_ ?_ ?_
  · rw [leftJob, old.same _ valid.node 1 (by decide)]; exact l
  · rw [rightJob, old.tag valid.node, old.same _ valid.node 2 (by decide)]; exact q
  · rw [assemble, old.tag valid.node]; exact i

theorem Budget.old (h : Budget s d j r) (grow : Old s u) : Budget u d j r := by
  induction h with
  | ret v b p => exact .ret (v.mono grow.grow) ((grow.route v _).trans b) (p.mono grow.grow)
  | store v b row => exact .store (v.mono grow.grow) ((grow.route v _).trans b) (row.old grow)
  | tail v b _ ih => exact .tail (v.mono grow.grow) ((grow.route v _).trans b) ih
  | pair v b _ _ _ l q i => exact .pair_old grow v b l q i
  | weaken _ le ih => exact ih.weaken le

def Paid (d : Nat) (s : World) (x : Key) (r : Nat) := Budget s d (.rewrite x) r

theorem paid_stable (d) : Stable (Paid d) := fun _ _ _ _ h _ _ b => Budget.old b h

theorem paid_mono (h : Sound (Paid d) s) (le : d ≤ e) : Sound (Paid e) s := by
  intro x r p hit
  obtain ⟨v,ptr,b⟩ := h p hit
  exact ⟨v,ptr,Budget.weaken b le⟩

theorem paid_done (h : Sound (Paid d) s) : Sound Done s := by
  intro x r p hit
  obtain ⟨v,ptr,b⟩ := h p hit
  exact ⟨v,ptr,Budget.erase b⟩

end FormLang.Stage2.TermHeap
