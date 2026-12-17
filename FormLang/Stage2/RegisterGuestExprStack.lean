import FormLang.Stage2.RegisterGuestExprAtom

/-!
# Concrete saved frames and nested loads

The inner reduction is allowed to use the entire stack above the new
pointer, but not the three saved words. The pop occurs after staging the
load row and *before* testing whether to redirect its destination.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa SelfHost.Stage1

variable {s t u : St} {bs : List Basic} {n base dest src next : Nat} {bind : Bool}

def init (s : St) : St :=
  setReg (setReg (setReg s R.dst (s.regs R.tmp)) R.left 0) R.op 0

theorem begin_run (s : St) : Run B.begin_expr s B.atom (init s) :=
  Run.assign (Run.assign (Run.assign (Run.label Run.refl)))

structure Saved (s : St) (m : Nat → Nat) : Prop where
  left : m (s.regs R.sp) = s.regs R.left
  op : m (s.regs R.sp + 1) = s.regs R.op
  dst : m (s.regs R.sp + 2) = s.regs R.dst

theorem Saved.frame {m m' : Nat → Nat} (h : Saved s m)
    (same : ∀ i, i < s.regs R.sp + 3 → m' i = m i) : Saved s m' :=
  ⟨(same _ (by omega)).trans h.left, (same _ (by omega)).trans h.op, (same _ (by omega)).trans h.dst⟩

structure Pushed (s t : St) : Prop extends Delta s t (s.regs R.sp) 1 [] where
  sp : t.regs R.sp = s.regs R.sp + 3
  bound : t.regs R.sp ≤ 5248
  op : t.regs R.op = 0
  dst : t.regs R.dst = s.regs R.tmp
  tmp : t.regs R.tmp = s.regs R.tmp
  saved : Saved s t.mem

private def push (s : St) : St :=
  let a := s.regs R.sp
  let t := store (read s) a (s.regs R.left)
  let t := store t (a+1) (s.regs R.op)
  let t := store t (a+2) (s.regs R.dst)
  setReg t R.sp (a+3)

private theorem open_run (space : s.regs R.sp < 5248) : Run B.open (read s) B.begin_expr (push s) := by
  refine Run.no (decide_eq_false (Nat.not_le.mpr space)) ?_
  iterate 3 refine Run.store ?_
  exact Run.assign (Run.jump (l := .begin_expr) Run.refl)

private theorem pushed (bound : s.regs R.sp + 3 ≤ 5248) : Pushed s (init (push s)) := by
  refine ⟨⟨rfl, rfl, ?_, At_nil _ _, ?_⟩, rfl, bound, rfl, rfl, rfl, ?_⟩
  · intro r hr
    have p : r ≠ R.p := fun eq => hr (by rw [eq]; decide)
    have sp : r ≠ R.sp := fun eq => hr (by rw [eq]; decide)
    have item : r ≠ R.item := fun eq => hr (by rw [eq]; decide)
    have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
    have dst : r ≠ R.dst := fun eq => hr (by rw [eq]; decide)
    have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
    simp [init,push,read,store,setReg,p,sp,item,op,dst,l]
  · intro i away _
    simp only [init,push,read,store,setReg,upd]
    repeat rw [ite_eq_right (by omega)]
  · constructor <;> simp [init,push,read,store,setReg,upd]

theorem push_run (room : s.regs R.pc < 75536) (tok : s.mem (s.regs R.p) = 91)
    (bound : s.regs R.sp + 3 ≤ 5248) : ∃ t, Run B.atom s B.atom t ∧ Pushed s t :=
  ⟨_, ((atom_open room tok).trans (open_run (by omega))).trans (begin_run _), pushed bound⟩

private def loadState (s : St) : St :=
  let t := setReg (minus s) R.p (s.regs R.p + 3)
  setReg (setReg t R.item (s.regs R.dst)) R.tmp (s.regs R.dst + 1)

private theorem stage_load (close : s.mem (s.regs R.p) = 93) (space : s.regs R.dst < 27) :
    Run B.close (minus s) B.pop (stage (loadState s) 3 (s.regs R.item) 0) := by
  refine Run.no (decide_eq_false (not_not_intro close)) (Run.assign ?_)
  refine Run.no (decide_eq_false (Nat.not_le.mpr space)) ?_
  iterate 2 refine Run.assign ?_
  exact Run.store (Run.store (Run.store Run.refl))

private def restore (s t : St) : St :=
  let u := setReg (setReg t R.sp (s.regs R.sp)) R.left (s.regs R.left)
  setReg (setReg u R.op (s.regs R.op)) R.dst (s.regs R.dst)

private def pop (t : St) : St :=
  let a := t.regs R.sp - 3
  let u := setReg (setReg t R.sp a) R.left (t.mem a)
  setReg (setReg u R.op (t.mem (a+1))) R.dst (t.mem (a+2))

private theorem pop_run (sp : t.regs R.sp = s.regs R.sp + 3) (saved : Saved s t.mem) :
    Run B.pop t B.write_value (restore s t) := by
  have eq : pop t = restore s t := by
    simp only [pop,restore,sp,Nat.add_sub_cancel,saved.left,saved.op,saved.dst]
  rw [← eq]
  iterate 4 refine Run.assign ?_
  exact Run.label Run.refl

private theorem restore_delta (s u : St) : Delta u (restore s (loadState u)) (s.regs R.sp) 1 [] := by
  refine Delta.plain rfl rfl ?_ rfl
  intro r hr
  have p : r ≠ R.p := fun eq => hr (by rw [eq]; decide)
  have sp : r ≠ R.sp := fun eq => hr (by rw [eq]; decide)
  have item : r ≠ R.item := fun eq => hr (by rw [eq]; decide)
  have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
  have dst : r ≠ R.dst := fun eq => hr (by rw [eq]; decide)
  have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
  have tmp : r ≠ R.tmp := fun eq => hr (by rw [eq]; decide)
  have unchanged : (minus u).regs r = u.regs r := by
    exact (ite_eq_right op).trans ((ite_eq_right op).trans (ite_eq_right l))
  simp [restore,loadState,setReg,p,sp,item,op,dst,l,tmp,unchanged]

/-- Read the frame back through *both* the inner writes and the three
new stores for the load. The unwritten destination is selected next. -/
private theorem restored_run (outer : Pushed s t) (inner : Reduced t u n bs src next)
    (low : 5200 ≤ s.regs R.sp) (pc : 10000 ≤ s.regs R.pc)
    (close : u.mem (u.regs R.p) = 93) (space : s.regs R.tmp < 27) :
    Run B.combine u B.write_value (stage (restore s (loadState u)) 3 (u.regs R.item) 0) := by
  have ht : 10000 ≤ t.regs R.pc := by rw [outer.pc]; exact pc
  have hu : 10000 ≤ u.regs R.pc := by rw [inner.pc]; omega
  have sp := outer.sp
  have cap := outer.bound
  have inside : u.regs R.sp = s.regs R.sp + 3 := inner.sp.trans sp
  have saved : Saved s u.mem := outer.saved.frame fun i lt =>
    inner.same i (.inl (by omega)) (.inl (by omega))
  have keep : Saved s (stage (loadState u) 3 (u.regs R.item) 0).mem := by
    apply saved.frame
    intro i lt
    exact stage_frame _ _ _ _ i (.inl (show i < u.regs R.pc by omega))
  have free : u.regs R.dst < 27 := by rw [inner.dst,outer.dst]; exact space
  exact ((first_close (inner.op.trans outer.op) close (by omega)).trans (stage_load close free)).trans
    (pop_run inside keep)

theorem load_run (outer : Pushed s t) (inner : Reduced t u n bs src next)
    (openPath : Run B.atom s B.atom t) (body : Run B.atom t B.combine u)
    (low : 5200 ≤ s.regs R.sp) (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : u.regs R.pc < 75672) (close : u.mem (u.regs R.p) = 93)
    (tmp : s.regs R.tmp = base) (space : base < 27) (sel : Select s (1+n+1) base dest bind) :
    ∃ v, Run B.atom s (written bind) v ∧ Reduced s v (1+n+1) (bs ++ [.ld dest src]) base (base+1) := by
  have le : s.regs R.sp ≤ t.regs R.sp := by rw [outer.sp]; omega
  have out := outer.toDelta.append (inner.toDelta.weaken le) pc
  have dst := inner.dst.trans (outer.dst.trans tmp)
  have r : Reduced s (restore s (loadState u)) (1+n+1) bs base (base+1) :=
    ⟨out.thenPlain (restore_delta s u) pc, rfl, rfl, rfl, fun _ => rfl, dst, congrArg (·+1) dst⟩
  have path := restored_run outer inner low pc close (by omega)
  exact r.write (i := .ld dest src) ((openPath.trans body).trans path) sel lo pc room
    (by rw [inner.item]; rfl)

end FormLang.Stage2.RegisterGuest.ExprExec
