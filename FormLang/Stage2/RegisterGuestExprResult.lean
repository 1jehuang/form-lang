import FormLang.Stage2.RegisterGuestExprReduce
import FormLang.Stage2.RegisterGuestPassSlot

/-! The initial frame, six operand return labels, and the bare-register copy. -/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa SelfHost SelfHost.Stage1 NamedScalar
open NamedParse (Names expression)
open NamedControl (MarkedRow erase)

variable {s t : St} {d : Dict} {ns vs : Names} {ts : MarkedRow}
  {base dest m n src next : Nat} {bind : Bool} {bs : List Basic}

def entryState (s : St) : St := init (setReg (setReg s R.start (s.regs R.p)) R.sp 5200)

theorem entry_run (s : St) : Run B.expression s B.atom (entryState s) :=
  Run.assign (Run.assign (Run.label (begin_run _)))

theorem length_eq {xs : NamedParse.Row} (spell : erase ts = xs) : xs.length = ts.length := by
  rw [← spell,erase,List.length_map]

theorem at_entry (e : Expr ns.length true) (env : Env d ns vs s)
    (tape : Tape d s.mem (s.regs R.p) ts) (spell : erase ts = expression ns e)
    (room : s.regs R.pc + 4*exprLast e < 75536) (tmp : s.regs R.tmp = base)
    (sel : Select (entryState s) ts.length base dest bind) (ok : (e.expand base dest 0).ok = true) :
    ∃ t, Run B.expression s (endAt bind e.held) t ∧
      Reduced (entryState s) t ts.length (e.expand base dest 0).code
        (e.expand base base 0).src (e.expand base dest 0).next := by
  have text := Text.ofTape tape
  rw [spell] at text
  rw [← length_eq spell] at sel ⊢
  have ctx : Context (entryState s) true base 0 := ⟨tmp,rfl,fun _ => ⟨rfl,tmp⟩⟩
  have entryEnv : Env d ns vs (entryState s) := ⟨env.sym,env.lo,env.pc⟩
  obtain ⟨t,path,out⟩ := reduce ns e entryEnv ctx text room sel ok
  exact ⟨_,(entry_run _).trans path,out⟩

theorem outer_regs (out : Delta (entryState s) t 5200 n bs) :
    ∀ r, r ∉ [R.p,R.start,R.pc,R.tmp,R.sp,R.left,R.op,R.item,R.dst] → t.regs r = s.regs r := by
  intro r free
  have hr : Free r := by
    simp only [Free,List.mem_cons,List.not_mem_nil,or_false] at free ⊢
    exact fun h => free (h.imp_right Or.inr)
  have start : r ≠ R.start := fun eq => free (by rw [eq]; decide)
  have sp' : r ≠ R.sp := fun eq => hr (by rw [eq]; decide)
  have dst : r ≠ R.dst := fun eq => hr (by rw [eq]; decide)
  have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
  have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
  rw [out.regs _ hr]
  simp [entryState,init,setReg,start,sp',dst,l,op]

theorem post (out : Delta (entryState s) t 5200 ts.length bs) (sp : t.regs R.sp = 5200) :
    ExprPost s t ts bs :=
  ⟨out.p, out.start, sp, out.pc, out.code, out.same, outer_regs out⟩

theorem minus_delta (s : St) : Delta s (minus s) 5200 0 [] := by
  refine Delta.plain rfl rfl ?_ rfl
  intro r hr
  have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
  have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
  exact (ite_eq_right op).trans ((ite_eq_right op).trans (ite_eq_right l))

/-- No other arithmetic token follows. The source register is transferred
from `item` to `left` before the mode dispatch. -/
theorem to_result (r : Reduced (entryState s) t n bs src next)
    (run : Run B.expression s B.combine t) (lo : 1500000 ≤ s.regs R.p)
    (pc : 10000 ≤ s.regs R.pc) (room : s.regs R.pc + 4*bs.length < 75672)
    (stop : s.mem (s.regs R.p + 3*n) ≠ 43 ∧ s.mem (s.regs R.p + 3*n) ≠ 45) :
    Run B.expression s B.result (minus t) ∧ Delta (entryState s) (minus t) 5200 n bs := by
  have cap : t.regs R.pc < 75672 := by rw [r.pc]; exact room
  have done : t.mem (t.regs R.p) ≠ 43 ∧ t.mem (t.regs R.p) ≠ 45 := by
    rw [r.look lo cap]; exact stop
  exact ⟨run.trans (first_result r.op done r.sp), r.toDelta.thenPlain (minus_delta _) pc⟩

/-- The mode checks are independent of the caller's stack depth. -/
theorem dispatch (mode : s.regs R.mode = m) (le : m ≤ 6) :
    Run B.result s (if m = 0 then B.copy else exprExit m) s := by
  by_cases a : m = 1
  · subst a; exact Run.yes (l := .address) (decide_eq_true mode) Run.refl
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 1 by omega)) ?_
  by_cases b : m = 2
  · subst b; exact Run.yes (l := .store) (decide_eq_true mode) Run.refl
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 2 by omega)) ?_
  by_cases c : m = 3
  · subst c; exact Run.yes (l := .comparison) (decide_eq_true mode) Run.refl
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 3 by omega)) ?_
  by_cases f : m = 4
  · subst f; exact Run.yes (l := .test) (decide_eq_true mode) Run.refl
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 4 by omega)) ?_
  by_cases g : m = 5
  · subst g; exact Run.yes (l := .vector_load) (decide_eq_true mode) Run.refl
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 5 by omega)) ?_
  by_cases h : m = 6
  · subst h; exact Run.yes (l := .broadcast) (decide_eq_true mode) Run.refl
  rw [ite_eq_left (show m = 0 by omega)]
  exact Run.no (decide_eq_false (show s.regs R.mode ≠ 6 by omega)) Run.refl

private def copied (s : St) : St :=
  let t := Pass.put4 s (s.regs R.pc) 0 (s.regs R.tmp) 0 0
  let u := Pass.put4 t (s.regs R.pc + 4) 1 (s.regs R.target) (s.regs R.left) (s.regs R.tmp)
  setReg u R.pc (s.regs R.pc + 8)

private theorem copy_run (free : s.regs R.tmp < 27) : Run B.copy s B.next_line (copied s) := by
  refine Run.no (decide_eq_false (Nat.not_le.mpr free)) ?_
  iterate 8 refine Run.store ?_
  exact Run.assign (Run.jump (l := .next_line) Run.refl)

private theorem copy_delta (s : St) : Delta s (copied s) 5200 0
    [.li (s.regs R.tmp) 0, .add (s.regs R.target) (s.regs R.left) (s.regs R.tmp)] := by
  let t := Pass.put4 s (s.regs R.pc) 0 (s.regs R.tmp) 0 0
  have same := Pass.put4_frame t (s.regs R.pc + 4) 1 (s.regs R.target) (s.regs R.left) (s.regs R.tmp)
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro r hr
    exact ite_eq_right (show r ≠ R.pc from fun eq => hr (by rw [eq]; decide))
  · change At _ _ ([0,s.regs R.tmp,0,0] ++ [1,s.regs R.target,s.regs R.left,s.regs R.tmp])
    rw [At_append]
    exact ⟨At_frame (Pass.put4_at _ _ _ _ _ _) (fun i _ hi => same i (.inl hi)),
      Pass.put4_at _ _ _ _ _ _⟩
  · intro i _ away
    change i < s.regs R.pc ∨ s.regs R.pc + 8 ≤ i at away
    exact (same i (by omega)).trans (Pass.put4_frame _ _ _ _ _ _ _ (by omega))

theorem copy (tmp : s.regs R.tmp = base) (target : s.regs R.target = dest)
    (left : s.regs R.left = src) (free : base < 27) :
    ∃ t, Run B.copy s B.next_line t ∧ Delta s t 5200 0 [.li base 0, .add dest src base] ∧
      t.regs R.sp = s.regs R.sp := by
  have out := copy_delta s
  rw [tmp,target,left] at out
  exact ⟨_,copy_run (by omega),out,rfl⟩

end FormLang.Stage2.RegisterGuest.ExprExec
