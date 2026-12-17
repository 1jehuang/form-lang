import FormLang.Stage2.ModuleGuestContract

/-! Memory footprints of consecutive guest writes. `Wrote` records both the
new data and equality everywhere else, even inside unused output space. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs SelfHost SelfHost.Stage1

variable {s t u : St} {a b v : Nat} {xs ys : Cells}

structure Wrote (s t : St) (a : Nat) (xs : Cells) : Prop where
  data : At t.mem a xs
  frame : ∀ k, k < a ∨ a + xs.length ≤ k → t.mem k = s.mem k

namespace Wrote

theorem nil (eq : t.mem = s.mem) : Wrote s t a [] :=
  ⟨At_nil _ _,fun _ _ => congrFun eq _⟩

theorem one (eq : t.mem = Isa.upd s.mem a v) : Wrote s t a [v] := by
  refine ⟨?_,fun k hk => ?_⟩
  · rw [eq,At_cons]; simp
  · rw [List.length_singleton] at hk
    rw [eq,upd_apply,ite_eq_right (by omega)]

theorem keep (wr : Wrote s t a xs) (data : At s.mem b ys)
    (sep : b + ys.length ≤ a ∨ a + xs.length ≤ b) : At t.mem b ys :=
  At_frame data fun k lo hi => wr.frame k (by omega)

theorem append (left : Wrote s t a xs) (right : Wrote t u b ys)
    (pos : b = a + xs.length) : Wrote s u a (xs ++ ys) := by
  subst b
  refine ⟨At_append.mpr ⟨right.keep left.data (.inl (Nat.le_refl _)),right.data⟩,?_⟩
  intro k hk
  rw [List.length_append] at hk
  exact (right.frame k (by omega)).trans (left.frame k (by omega))

theorem cons (left : Wrote s t a [v]) (right : Wrote t u b ys)
    (pos : b = a + 1) : Wrote s u a (v :: ys) := left.append right pos

theorem cast (wr : Wrote s t a xs) (addr : a = b) (bytes : xs = ys) : Wrote s t b ys :=
  addr ▸ bytes ▸ wr

theorem table (wr : Wrote s t a xs) (heap : t.regs R.heap = s.regs R.heap)
    (lo : 5000 < a) (hi : a + xs.length ≤ 3700000) : TableFrame s t :=
  ⟨heap,wr.frame _ (.inl lo),fun _ l _ => wr.frame _ (.inr (Nat.le_trans hi l)),
   fun _ l _ => wr.frame _ (.inr (by omega))⟩

end Wrote

theorem TableFrame.trans (a : TableFrame s t) (b : TableFrame t u) : TableFrame s u :=
  ⟨b.heap.trans a.heap,b.root.trans a.root,
   fun k lo hi => (b.nodes k lo hi).trans (a.nodes k lo hi),
   fun k lo hi => (b.data k lo hi).trans (a.data k lo hi)⟩

theorem TableFrame.of_eq (mem : t.mem = s.mem) (heap : t.regs R.heap = s.regs R.heap) :
    TableFrame s t := ⟨heap,congrFun mem _,fun _ _ _ => congrFun mem _,fun _ _ _ => congrFun mem _⟩

/-- Selector and the two NUL-terminated normalized sections in the large
production mailbox. The two parts are not individually padded. -/
structure Input (imp root : Cells) (s : St) : Prop where
  large : s.mem 524284 = 524288
  data : At s.mem 8500000 (imp ++ 0 :: (root ++ [0]))

end FormLang.Stage2.ModuleGuest
