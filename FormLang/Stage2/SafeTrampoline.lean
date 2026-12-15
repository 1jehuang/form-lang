import FormLang.Stage2.SafeLink
import FormLang.Stage2.NativeLoopExit

/-! A linked execution certificate can cross local `asm` boundaries. This is
needed for the far-exit trampoline in the first pass, whose standalone jump
fragments do not individually halt at the ends of their own lists. -/
namespace FormLang.Stage2.SafeLink
open Isa Backend.Rv64 NativePass

def Block (a : Stmt) (s t : MSt) : Prop := ∀ {C p}, CodeAt C p (compile a) →
  Path C Resource.memoryEnd p s (p + (compile a).length) t

variable {a b : Stmt} {s t u : MSt} {r : Nat}

theorem Run.block (h : Run a s t) : Block a s t := fun hc => h.path_of_le (Nat.le_refl _) hc

theorem Block.seq (h : Block a s t) (k : Block b t u) : Block (.seq a b) s u := by
  intro C p hc
  simp only [compile] at hc ⊢
  exact ((h hc.left).trans (k hc.right)).cast rfl (by simp; omega)

theorem Block.ifz_z (zero : s.regs r = 0) (h : Block a s t) : Block (.ifz r a b) s t := by
  intro C p hc
  simp only [compile] at hc ⊢
  have hb := single (N := Resource.memoryEnd) (s := s) hc.left.left.left trivial
  simp only [stepI,zero,ite_true] at hb
  refine (hb.trans ((h hc.right).cast ?_ rfl)).cast rfl ?_ <;> simp <;> omega

theorem Block.ifz_nz (nz : s.regs r ≠ 0) (h : Block b s t) : Block (.ifz r a b) s t := by
  intro C p hc
  simp only [compile] at hc ⊢
  have hb := single (N := Resource.memoryEnd) (s := s) hc.left.left.left trivial
  simp only [stepI,nz,ite_false] at hb
  have hj := single (N := Resource.memoryEnd) (s := t) hc.left.right trivial
  simp only [stepI] at hj
  refine ((hb.trans ((h hc.left.left.right).cast ?_ rfl)).trans (hj.cast ?_ rfl)).cast rfl ?_ <;> simp <;> omega

theorem Block.whole (h : Block a s t) :
    ∃ c n, SRun (compile a) Resource.memoryEnd 0 s (compile a).length t c n := by
  have run := h (codeAt_self _)
  rw [Int.zero_add] at run
  exact run.run

theorem Block.protected {a s t} (h : Block a s t) : Protected (compile a) Resource.memoryEnd 0 s := by
  have path := h (codeAt_self _)
  rw [Int.zero_add] at path
  intro q u cost i pre read
  exact path.closed (fetch_end _) pre read

/-- Safe replacement in any sequence or conditional context. -/
def Replace (a b : Stmt) := ∀ {s t}, Run a s t → Block b s t

theorem Replace.same (a : Stmt) : Replace a a := fun h => h.block

theorem Replace.seq {a' b'} (ha : Replace a a') (hb : Replace b b') :
    Replace (.seq a b) (.seq a' b') := by
  intro s t h
  cases h with | seq x y => exact Block.seq (ha x) (hb y)

theorem Replace.branch {a' b'} (ha : Replace a a') (hb : Replace b b') :
    Replace (.ifz r a b) (.ifz r a' b') := by
  intro s t h
  cases h with
  | ifz_z z x => exact Block.ifz_z z (ha x)
  | ifz_nz nz x => exact Block.ifz_nz nz (hb x)

theorem Replace.far {lp : Stmt} (eq : compile lp = loopCode r (compile b)) :
    Replace (.whilenz r b) lp := by
  intro s t h C p hc
  rw [eq] at hc ⊢
  unfold loopCode at hc ⊢
  generalize he : Stmt.whilenz r b = a at h
  induction h with
  | @w_z _ _ s zero =>
    cases he
    have test := single (N := Resource.memoryEnd) (s := s) hc.left.left trivial
    have exit := single (N := Resource.memoryEnd) (s := s) hc.left.right.right trivial
    simp only [stepI, zero, ite_true, List.length_singleton] at test exit
    refine (test.trans (exit.cast ?_ rfl)).cast rfl ?_ <;> simp <;> omega
  | @w_nz _ _ s mid t nz run _ _ ih =>
    cases he
    have test := single (N := Resource.memoryEnd) (s := s) hc.left.left trivial
    have skip := single (N := Resource.memoryEnd) (s := s) hc.left.right.left trivial
    have back := single (N := Resource.memoryEnd) (s := mid) hc.right.right trivial
    have body := run.block hc.right.left
    simp only [stepI,nz,ite_false,List.length_singleton] at test skip back
    refine (((test.trans skip).trans (body.cast ?_ rfl)).trans (back.cast ?_ ?_)).trans (ih rfl)
    all_goals simp <;> omega
  | _ => contradiction

end FormLang.Stage2.SafeLink
