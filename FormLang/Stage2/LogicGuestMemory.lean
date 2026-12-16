import FormLang.Stage2.LogicGuestFrame

/-! Shared RAM at the boundary between tactics. A waiting goal records
only a length, not a copy of the context. The lengths decrease down the
stack, so the next append preserves every waiting prefix. Active scope
heads point into a separate, monotonically allocated parent table. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 LogicCheck

def sp (gs : List Goal) := 6000 + 2 * gs.length

theorem sp_cons (g : Goal) (gs : List Goal) : sp (g :: gs) = sp gs + 2 := by
  simp only [sp, List.length_cons]; omega

def leader (xs : List Nat) := xs.headD 0

def Chain (m : Mem) (used : Nat) : List Nat → Prop
  | [] => True
  | i :: is => 0 < i ∧ i ≤ used ∧ m (80000+i) = leader is ∧ Chain m used is

structure Context (d : Layout) (m : Mem) (xs : List Nat) : Prop where
  saved : At m 24001 xs
  valid : ∀ x ∈ xs, d.ptr x

/-- Also meaningful for the empty-stack sentinel, whose scope head
is *not* initialized by the guest. -/
structure Head (d : Layout) (m : Mem) (p : Nat) (g : Goal) : Prop where
  target : m p = g.target
  valid : d.ptr g.target
  depth : m (p+1) = g.ctx.length
  ctx : Context d m g.ctx

structure Slot (d : Layout) (m : Mem) (used p : Nat) (g : Goal) : Prop extends Head d m p g where
  start : m (50000+p) = leader g.scope
  chain : Chain m used g.scope

def Stack (d : Layout) (m : Mem) (used limit : Nat) : List Goal → Prop
  | [] => True
  | g :: gs => Slot d m used (sp (g :: gs)) g ∧ g.ctx.length ≤ limit ∧
      Stack d m used g.ctx.length gs

structure Fixed (d : Layout) (m : Mem) : Prop where
  input : At m base d.frame
  zeroGoal : m 6000 = d.root
  zeroDepth : m 6001 = 0
  zeroHyp : m 24000 = d.root

/-- `n` records remain. Each iteration adds at most one goal, one index,
and two context words. -/
structure Ram (d : Layout) (m : Mem) (n used : Nat) (gs : List Goal) : Prop extends Fixed d m where
  room : gs.length + n ≤ 8193
  count : used + n ≤ 8192
  stack : Stack d m used (16384 - 2*n) gs

/-- These are the parts of RAM that even a successful tactic may not
change: everything below the top, the shared prefix, old parent links,
and the input. The old top and fresh words are free. -/
def Keeps (p c u : Nat) (m m' : Mem) : Prop := ∀ i,
  (i < p ∨ (24000 ≤ i ∧ i ≤ 24000+c) ∨ (50000 ≤ i ∧ i < 50000+p) ∨
   (80000 ≤ i ∧ i ≤ 80000+u) ∨ base ≤ i) → m' i = m i

variable {d : Layout} {m m' : Mem} {u u' p c k v : Nat} {xs : List Nat} {gs : List Goal}

theorem Keeps.refl : Keeps p c u m m := fun _ _ => rfl

theorem Keeps.write (old : Keeps p c u m m') (free :
    p ≤ k ∧ (k < 24000 ∨ 24000+c < k) ∧ (k < 50000 ∨ 50000+p ≤ k) ∧
    (k < 80000 ∨ 80000+u < k) ∧ k < base) :
    Keeps p c u m (upd m' k v) := by
  intro i hi
  rw [upd_apply, ite_eq_right (show i ≠ k by omega)]
  exact old i hi

theorem Fixed.keep (fixed : Fixed d m) (h : Keeps p c u m m') (lo : 6001 < p) : Fixed d m' := by
  refine ⟨At_frame fixed.input (fun i ge _ => h i (by simp [ge])), ?_, ?_, ?_⟩
  · exact (h _ (.inl (by omega))).trans fixed.zeroGoal
  · exact (h _ (.inl lo)).trans fixed.zeroDepth
  · exact (h _ (.inr (.inl (by omega)))).trans fixed.zeroHyp

theorem Chain.keep (old : Chain m u xs) (h : Keeps p c u m m') (le : u ≤ u') :
    Chain m' u' xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨pos,bound,link,rest⟩ := old
    exact ⟨pos, Nat.le_trans bound le,
      (h _ (.inr (.inr (.inr (.inl (by omega)))))).trans link, ih rest⟩

theorem Context.keep (old : Context d m xs) (h : Keeps p c u m m') (le : xs.length ≤ c) :
    Context d m' xs := by
  exact ⟨At_frame old.saved (fun i lo hi => h i (.inr (.inl (by omega)))), old.valid⟩

theorem Context.push (old : Context d m xs) {x : Nat} (ptr : d.ptr x) :
    Context d (upd m (24000 + (xs.length+1)) x) (xs ++ [x]) := by
  refine ⟨?_, ?_⟩
  · rw [show 24000 + (xs.length+1) = 24001 + xs.length by omega]
    exact At_snoc old.saved x
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact old.valid y h
    · exact List.mem_singleton.mp h ▸ ptr

theorem Context.read (old : Context d m xs) {i x : Nat} (h : hyp xs i = some x) :
    0 < i ∧ i ≤ xs.length ∧ m (24000+i) = x ∧ d.ptr x := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [hyp] at h
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp h
    rw [show 24000 + (i+1) = 24001 + i by omega]
    exact ⟨Nat.succ_pos _, bound, (old.saved i bound).trans eq, old.valid _ (List.mem_of_getElem? h)⟩

private theorem Stack.keep {l l' : Nat} (old : Stack d m u l gs) (h : Keeps p c u m m')
    (below : sp gs + 1 < p) (prefixLen : l ≤ c) (le : l ≤ l') (grow : u ≤ u') :
    Stack d m' u' l' gs := by
  induction gs generalizing l l' with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨slot,len,rest⟩ := old
    have top := h (sp (g::gs)) (.inl (by omega))
    have depth := h _ (.inl below)
    have index := h (50000+sp (g::gs)) (.inr (.inr (.inl (by omega))))
    refine ⟨⟨⟨top.trans slot.target, slot.valid, depth.trans slot.depth,
      slot.ctx.keep h (by omega)⟩, index.trans slot.start, slot.chain.keep h grow⟩,
      Nat.le_trans len le, ih rest ?_ (by omega) (Nat.le_refl _)⟩
    rw [sp_cons] at below; omega

/-- Immutable data and pre-state for *one* iteration. The counted loop
has `left+1` iterations at entry. No predicate about the tactic itself. -/
structure Job where
  d : Layout
  m : Mem
  pc : Nat
  left : Nat
  used : Nat
  goals : List Goal
  ram : Ram d m (left+1) used goals

namespace Job
variable (j : Job)

def g : Goal := j.goals.headD ⟨j.d.root,[],[]⟩
def rest : List Goal := j.goals.tail
def live : Bool := !j.goals.isEmpty
def addr : Nat := sp j.goals

theorem actual (ok : j.live = true) : j.goals = j.g :: j.rest := by
  unfold live at ok
  unfold g rest
  cases h : j.goals <;> simp_all

theorem here (ok : j.live = true) : j.addr = sp j.rest + 2 := by
  rw [addr, j.actual ok, sp_cons]

theorem top (ok : j.live = true) : Slot j.d j.m j.used j.addr j.g ∧
    j.g.ctx.length ≤ 16384 - 2*(j.left+1) ∧ Stack j.d j.m j.used j.g.ctx.length j.rest := by
  have old := j.ram.stack
  rw [addr, j.actual ok]
  rw [j.actual ok] at old
  exact old

theorem head : Head j.d j.m j.addr j.g ∧ j.g.ctx.length ≤ 16384 - 2*(j.left+1) := by
  by_cases ok : j.live = true
  · exact ⟨(j.top ok).1.toHead, (j.top ok).2.1⟩
  · have empty : j.goals = [] := by simpa [live] using ok
    rw [g, addr, empty]
    exact ⟨⟨j.ram.zeroGoal,j.d.valid,j.ram.zeroDepth,⟨At_nil _ _,by simp⟩⟩, Nat.zero_le _⟩

theorem bounds : 6000 ≤ j.addr ∧ j.addr ≤ 22384 ∧ j.g.ctx.length ≤ 16382 ∧ j.used ≤ 8191 := by
  have := j.ram.room
  have := j.ram.count
  have := j.head.2
  unfold addr sp; omega

theorem pop (ok : j.live = true) : Ram j.d j.m j.left j.used j.rest := by
  obtain ⟨_,len,rest⟩ := j.top ok
  have room := j.ram.room
  have count := j.ram.count
  rw [j.actual ok, List.length_cons] at room
  refine ⟨j.ram.toFixed, by omega, by omega,
    rest.keep Keeps.refl (Nat.lt_succ_self _) (Nat.le_refl _) ?_ (Nat.le_refl _)⟩
  omega

/-- Common frame rule for replacing the active goal. In particular,
changing the global index count does *not* change any pending scope. -/
theorem replace (ok : j.live = true) {m' : Mem} {u' : Nat} {g' : Goal}
    (saved : Keeps j.addr j.g.ctx.length j.used j.m m')
    (count : j.used ≤ u' ∧ u' ≤ j.used+1)
    (depth : j.g.ctx.length ≤ g'.ctx.length ∧ g'.ctx.length ≤ j.g.ctx.length+2)
    (slot : Slot j.d m' u' j.addr g') : Ram j.d m' j.left u' (g' :: j.rest) := by
  obtain ⟨_,len,rest⟩ := j.top ok
  have room := j.ram.room
  have cap := j.ram.count
  rw [j.actual ok, List.length_cons] at room
  have loc := j.here ok
  refine ⟨j.ram.toFixed.keep saved (by unfold sp at loc; omega), by simp; omega, by omega, ?_⟩
  rw [Stack, sp_cons, ← loc]
  exact ⟨slot, by omega, rest.keep saved (by omega) (Nat.le_refl _) depth.1 count.1⟩

end Job
end FormLang.Stage2.LogicGuest
