import FormLang.Stage2.RegisterGuestExprFault

/-!
# Expression guard failures at the public entry

Rejection is a concrete path to `halt`. It preserves publication and all
memory except live scratch and a prefix of the expected output. There is
no claim that an interrupted parse restores the stack pointer.
-/
namespace FormLang.Stage2.RegisterGuest
open Isa NamedScalar SelfHost ExprExec
open NamedParse (Names expression)
open NamedControl (MarkedRow erase)

structure ExprRefused (s t : St) (ts : MarkedRow) (bs : List Basic) : Prop where
  start : t.regs R.start = s.regs R.p
  p : ∃ k, k ≤ ts.length ∧ t.regs R.p = s.regs R.p + 3*k
  rows : ∃ part, List.IsPrefix part bs ∧ t.regs R.pc = s.regs R.pc + 4*part.length ∧
    At t.mem (s.regs R.pc) (assemble (part.map Instr.basic))
  bound : t.regs R.pc < 75672 ∨ t.regs R.pc = s.regs R.pc
  same : ∀ i, (i < 5200 ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) → t.mem i = s.mem i
  regs : ∀ r, r ∉ [R.p,R.start,R.pc,R.tmp,R.sp,R.left,R.op,R.item,R.dst] → t.regs r = s.regs r

variable {s t : St} {d : Dict} {ns vs : Names} {ts : MarkedRow} {bs : List Basic}

theorem ExprRefused.high (h : ExprRefused s t ts bs) (i : Nat) (lo : 75672 ≤ i) :
    t.mem i = s.mem i := by
  have := h.bound
  exact h.same i (.inr (by omega)) (by omega)

theorem ExprRefused.split (h : ExprRefused s t ts bs) : t.mem 524285 = s.mem 524285 :=
  h.high _ (by decide)

theorem ExprRefused.total (h : ExprRefused s t ts bs) : t.mem 524287 = s.mem 524287 :=
  h.high _ (by decide)

/-- `dest` can also be the named assignment target. The failing path
never consults the final binding, so neither mode nor lookahead is needed. -/
theorem expr_refuse (e : Expr ns.length true) (base dest : Nat) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) ts) (spell : erase ts = expression ns e)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = base)
    (bad : ¬(s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base dest 0).ok = true)) :
    ∃ t, Run B.expression s B.halt t ∧ ExprRefused s t ts (e.expand base dest 0).code := by
  have text := Text.ofTape tape
  rw [spell] at text
  have env : Env d ns vs (entryState s) := ⟨sym,lo,pc⟩
  have ctx : Context (entryState s) true base 0 := ⟨tmp,rfl,fun _ => ⟨rfl,tmp⟩⟩
  obtain ⟨t,k,part,path,le,pre,out,cap⟩ := reject ns e env ctx text bad
  rw [length_eq spell] at le
  refine ⟨_,(entry_run _).trans path,out.start,⟨k,le,out.p⟩,⟨part,pre,out.pc,out.code⟩,cap,out.same,?_⟩
  intro r free
  have hr : Free r := by
    simp only [Free,List.mem_cons,List.not_mem_nil,or_false] at free ⊢
    exact fun h => free (h.imp_right Or.inr)
  have start : r ≠ R.start := fun eq => free (by rw [eq]; decide)
  have sp : r ≠ R.sp := fun eq => hr (by rw [eq]; decide)
  have dst : r ≠ R.dst := fun eq => hr (by rw [eq]; decide)
  have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
  have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
  rw [out.regs _ hr]
  simp [entryState,init,setReg,start,sp,dst,l,op]

/-- Resource version. The endpoint `base = 27` still admits a bare
register, and the sixteenth frame is usable but cannot push another. -/
theorem expr_over (e : Expr ns.length true) (base dest : Nat) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) ts) (spell : erase ts = expression ns e)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (tmp : s.regs R.tmp = base)
    (range : base ≤ 27)
    (bad : 75536 ≤ s.regs R.pc + 4*exprLast e ∨ 27 < base + e.need ∨ 16 < e.depth) :
    ∃ t, Run B.expression s B.halt t ∧ ExprRefused s t ts (e.expand base dest 0).code := by
  apply expr_refuse e base dest sym tape spell lo pc tmp
  rw [e.ok_iff _ _ _ range (by decide)]
  omega

end FormLang.Stage2.RegisterGuest
