import FormLang.Stage2.TermHeapCall

/-!
# Representing the checker on the actual word ranges

The only global words are witness and target pointers. A saved frame is
exactly three words, with a scalar universe level. `Pile` starts at the
floor, so it cannot use a word belonging to a suspended operand. None of
these layout predicates contains a typing derivation, kernel step or check.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

structure Regs where
  globals : Nat
  ctx : Nat
  floor : Nat
  sp : Nat

def context (bs : List Binder) := 50000 + 3*bs.length
def floorOf (bs : List Binder) := (State.mk [] bs []).floor
def above (base : Nat) (es : List Entry) := base + 2*es.length

def regs (σ : State) : Regs := ⟨σ.globals.length,context σ.binders,σ.floor,σ.sp⟩

/-- `Cells` uses the same order for a global and for an operand. -/
structure Cells (s : World) (p : Nat) (e : Entry) : Prop where
  term : Rep s (s.mem p) e.term
  type : Rep s (s.mem (p+1)) e.type

def Globals (s : World) (ds : List Decl) := ∀ ⦃i d⦄, ds[i]? = some d →
  Cells s (root (i+i)) ⟨d.witness,d.target⟩

def Pile (s : World) (base : Nat) : List Entry → Prop
  | [] => True
  | e :: es => Cells s (above base es) e ∧ Pile s base es

structure Frame (s : World) (bs : List Binder) (b : Binder) : Prop where
  prior : s.mem (context bs) = floorOf bs
  domain : Rep s (s.mem (context bs+1)) b.domain
  sort : s.mem (context bs+2) = b.level
  fits : b.level < 2^64
  saved : Pile s (floorOf bs) b.saved

def Frames (s : World) : List Binder → Prop
  | [] => True
  | b :: bs => Frame s bs b ∧ Frames s bs

structure Layout (s : World) (σ : State) (elapsed : Nat) : Prop where
  ready : Ready s elapsed
  globalCap : σ.globals.length ≤ 16384
  depth : σ.binders.length ≤ 8192
  space : σ.sp ≤ 524284
  globals : Globals s σ.globals
  frames : Frames s σ.binders
  stack : Pile s σ.floor σ.stack

/-- Only the specified half-open interval of live caller memory may be
changed. Interner, memo and continuation writes need not be listed here. -/
structure Writes (s u : World) (lo hi elapsed : Nat) : Prop extends Old s u where
  ready : Ready u elapsed
  frame : ∀ a, Low a → a < lo ∨ hi ≤ a → u.mem a = s.mem a

def Between (s u : World) (l h : Nat) := ∀ a, l ≤ a → a < h → u.mem a = s.mem a

def InputSame (s u : World) := Between s u 524288 1600000

variable {s t u : World} {ds : List Decl} {bs : List Binder} {b : Binder}
  {es : List Entry} {e : Entry} {σ : State} {d i k p n j h : Nat} {x : Term}

theorem Layout.boot (m) : Layout (boot m) initial 0 :=
  ⟨Ready.boot m,by decide,by decide,by decide,fun _ _ bad => (by cases bad),trivial,trivial⟩

theorem Layout.mono (layout : Layout s σ d) (le : d ≤ n) : Layout s σ n :=
  {layout with ready := layout.ready.mono le}

theorem above_cons (k e es) : above k (e :: es) = above k es + 2 := by
  simp [above,Nat.mul_add,Nat.add_assoc]

theorem context_cons (b bs) : context (b :: bs) = context bs + 3 := by
  simp [context,Nat.mul_add,Nat.add_assoc]

theorem floor_cons (b bs) : floorOf (b :: bs) = above (floorOf bs) b.saved := by
  simp only [floorOf,State.floor,above,List.map_cons,List.sum_cons]; omega

theorem floor_min (bs) : 100000 ≤ floorOf bs := Nat.le_add_right ..

theorem sp_min (σ : State) : 100000 ≤ σ.sp :=
  Nat.le_trans (floor_min σ.binders) (Nat.le_add_right ..)

theorem floor_le_sp (σ : State) : σ.floor ≤ σ.sp := Nat.le_add_right ..

theorem Rep.asSort (r : Rep s p x) (eq : s.mem p = 0) : x = .sort (s.mem (p+1)) := by
  rw [r.tag_eq] at eq
  cases r with
  | sort a => rw [a.a]
  | var | pi | lam | app => simp [tag] at eq

theorem Rep.level (r : Rep s p (.sort n)) (heap : Heap s) : n < 2^64 := by
  cases r with
  | sort row =>
    have args := heap.atPtr row.ptr
    rw [read_eq row] at args
    exact args.2.2.1

theorem Rep.asPi (r : Rep s p x) (eq : s.mem p = 2) :
    ∃ a b, x = .pi a b ∧ Rep s (s.mem (p+1)) a ∧ Rep s (s.mem (p+2)) b := by
  rw [r.tag_eq] at eq
  cases r with
  | pi _ _ l r => exact ⟨_,_,rfl,l,r⟩
  | sort | var | lam | app => simp [tag] at eq

theorem Rep.stored (r : Rep s p x) (heap : Heap s) : Stored s p x := ⟨r,r.normal heap.safe⟩

theorem Cells.old (cell : Cells s p e) (old : Old s u)
    (l : u.mem p = s.mem p) (r : u.mem (p+1) = s.mem (p+1)) : Cells u p e :=
  ⟨by rw [l]; exact cell.term.old old,by rw [r]; exact cell.type.old old⟩

theorem Globals.old (g : Globals s ds) (old : Old s u)
    (same : Between s u 10000 (root (ds.length+ds.length))) : Globals u ds := by
  intro i d hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  exact (g hit).old old (same _ (by unfold root; omega) (by unfold root; omega))
    (same _ (by unfold root; omega) (by unfold root; omega))

theorem Pile.old (pile : Pile s k es) (old : Old s u) (same : Between s u k (above k es)) :
    Pile u k es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    rw [above_cons] at same
    have le : k ≤ above k es := Nat.le_add_right ..
    exact ⟨pile.1.old old (same _ le (by omega)) (same _ (by omega) (by omega)),
      ih pile.2 (fun _ l h => same _ l (by omega))⟩

theorem Frames.old (frames : Frames s bs) (old : Old s u)
    (ctx : Between s u 50000 (context bs)) (stack : Between s u 100000 (floorOf bs)) :
    Frames u bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    rw [context_cons] at ctx
    rw [floor_cons] at stack
    have lo : 50000 ≤ context bs := Nat.le_add_right ..
    have base := floor_min bs
    have max : floorOf bs ≤ above (floorOf bs) b.saved := Nat.le_add_right ..
    obtain ⟨frame,rest⟩ := frames
    refine ⟨⟨(ctx _ lo (by omega)).trans frame.prior,?_,
      (ctx _ (by omega) (by omega)).trans frame.sort,frame.fits,
      frame.saved.old old (fun _ l h => stack _ (by omega) h)⟩,
      ih rest (fun _ l h => ctx _ l (by omega)) (fun _ l h => stack _ l (by omega))⟩
    rw [ctx _ (by omega) (by omega)]; exact frame.domain.old old

/-- `ctx - arg - arg - arg` at `local`, in reverse binder order. -/
def localSlot (ctx i : Nat) := ctx-i-i-i

theorem Frames.localAt (frames : Frames s bs) (lt : i < bs.length) :
    ∃ b, bs[i]? = some b ∧ Rep s (s.mem (localSlot (context bs) (i+1)+1)) b.domain := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    rw [context_cons]
    cases i with
    | zero =>
      rw [show localSlot (context bs+3) (0+1) = context bs by unfold localSlot; omega]
      exact ⟨b,rfl,frames.1.domain⟩
    | succ i =>
      rw [show localSlot (context bs+3) (i+1+1) = localSlot (context bs) (i+1)
        by unfold localSlot; omega]
      obtain ⟨b,hit,rep⟩ := ih frames.2 (Nat.lt_of_succ_lt_succ lt)
      exact ⟨b,hit,rep⟩

theorem Writes.input (w : Writes s u p h d) (endAt : h ≤ 524288) : InputSame s u :=
  fun _ _ _ => w.frame _ (.inr (by omega)) (by omega)

theorem Writes.watermark (w : Writes s u p h d) (start : 9902 < p) : u.mem 9902 = s.mem 9902 :=
  w.frame _ (.inl (by decide)) (.inl start)

theorem Layout.push (layout : Layout s σ d) (room : σ.sp ≤ 524282)
    (w : Writes s u σ.sp (σ.sp+2) n) (cell : Cells u σ.sp e) : Layout u (σ.push e) n := by
  have floor := floor_le_sp σ
  have lo := sp_min σ
  have depth := layout.depth
  have cap := layout.globalCap
  have stack : Between s u 100000 σ.sp := fun _ l h => w.frame _ (.inr (by omega)) (.inl h)
  have grow := w.toOld
  refine ⟨w.ready,cap,depth,?_,layout.globals.old grow ?_,layout.frames.old grow ?_ ?_,
    cell,layout.stack.old grow (fun _ l h => stack _ (by have : 100000 ≤ σ.floor := floor_min _; omega) h)⟩
  · change above σ.floor (e :: σ.stack) ≤ _
    rw [above_cons]; exact Nat.add_le_add_right room 2
  · intro a l h; unfold root at h
    exact w.frame _ (.inl (by omega)) (.inl (by omega))
  · intro a l h; unfold context at h
    exact w.frame _ (.inl (by omega)) (.inl (by omega))
  · change Between s u 100000 σ.floor
    exact fun _ l h => stack _ l (by omega)

/-- Forget exactly the active segment, then pop the top frame. No physical
stack write is needed before constructing the new Pi or lambda cell. -/
theorem Layout.outside (layout : Layout s ⟨ds,b :: bs,es⟩ d) :
    Layout s ⟨ds,bs,b.saved⟩ d := by
  have size := layout.depth
  change (b :: bs).length ≤ _ at size
  have bound := Nat.le_trans (floor_le_sp _) layout.space
  change floorOf (b :: bs) ≤ _ at bound
  rw [floor_cons] at bound
  exact ⟨layout.ready,layout.globalCap,Nat.le_of_succ_le size,bound,layout.globals,
    layout.frames.2,layout.frames.1.saved⟩

theorem Layout.pop (layout : Layout s ⟨ds,bs,e :: es⟩ d) : Layout s ⟨ds,bs,es⟩ d := by
  have cap := layout.space
  change above (floorOf bs) (e :: es) ≤ _ at cap
  rw [above_cons] at cap
  exact ⟨layout.ready,layout.globalCap,layout.depth,Nat.le_of_add_right_le cap,layout.globals,
    layout.frames,layout.stack.2⟩

end FormLang.Stage2.TermHeap
