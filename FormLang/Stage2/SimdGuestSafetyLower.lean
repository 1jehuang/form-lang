import FormLang.Stage2.SimdGuestRun
import FormLang.Stage2.LinuxSeedHeader
import FormLang.Backend.Rv64Execution

/-!
# Lower-half safety through the actual named lowering

The host arena is twice the size of `guestWords`. A return through the
host bounds checks alone would not establish the required separation.
Instead, propagate safety *backwards* through each named command, using
the stricter bound both for loads and for stores. The compared words can
be full-width: the generated ADD computes their absolute difference.
-/
namespace FormLang.Stage2.SimdGuest.Safety
open Isa (MSt Basic Instr execB upd CodeAt fetch stepI)
open NamedScalar (State Expr Line view run)
open NamedControl (Test Cmp gate edge takes)
open LinuxSeed (guestWords)
open Backend.Rv64 (ReachableSafe Safe)

variable {n : Nat} {b : Bool} {s : MSt} {a : State n} {code : List Instr} {pc : Int}

structure Fits (a : State n) : Prop where
  regs : ∀ i, a.regs i < 2^64
  mem : ∀ i, i < guestWords → a.mem i < 2^64

def Bounded {b : Bool} (e : Expr n b) (a : State n) : Prop :=
  match e with
  | .reg _ | .lit _ => True
  | .load addr => Bounded addr a ∧ addr.eval a < guestWords
  | .bin x .add y => Bounded x a ∧ Bounded y a ∧ x.eval a + y.eval a < 2^64
  | .bin x .sub y => Bounded x a ∧ Bounded y a

def Checked (l : Line n) (a : State n) : Prop :=
  match l with
  | .assign _ e => Bounded e a
  | .store addr e => Bounded addr a ∧ Bounded e a ∧ addr.eval a < guestWords

theorem Fits.eval (fit : Fits a) {e : Expr n b} (ok : Bounded e a) : e.eval a < 2^64 := by
  induction e with
  | reg i => exact fit.regs i
  | lit k => exact k.isLt
  | load addr => exact fit.mem _ ok.2
  | bin x op y ih _ =>
    cases op with
    | add => exact ok.2.2
    | sub => exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ih ok.1)

theorem Fits.line (fit : Fits a) {l : Line n} (ok : Checked l a) : Fits (l.eval a) := by
  cases l with
  | assign i e =>
    refine ⟨fun j => ?_,fit.mem⟩
    rw [Line.eval]; dsimp only; split
    · exact fit.eval ok
    · exact fit.regs j
  | store addr e =>
    refine ⟨fit.regs,fun j hj => ?_⟩
    rw [Line.eval]; dsimp only; split
    · exact fit.eval ok.2.1
    · exact fit.mem j hj

/-- The continuation is at the actual successor, not a syntactic fallthrough. -/
theorem prior {i : Instr} (f : fetch code pc = some i) (ok : Safe guestWords i s)
    (tail : ReachableSafe code guestWords (stepI i pc s).1 (stepI i pc s).2.1) :
    ReachableSafe code guestWords pc s := by
  intro q u c j path read
  cases path with
  | refl => cases Option.some.inj (f.symm.trans read); exact ok
  | step get step rest =>
    cases Option.some.inj (f.symm.trans get)
    rw [step] at tail
    exact tail rest read

private def Straight : List Basic → MSt → Prop
  | [], _ => True
  | i :: is, s => Safe guestWords (.basic i) s ∧ Straight is (execB i s)

private theorem Straight.append {xs ys : List Basic} (left : Straight xs s)
    (right : Straight ys (run xs s)) : Straight (xs ++ ys) s := by
  induction xs generalizing s with
  | nil => exact right
  | cons _ _ ih => exact ⟨left.1, ih left.2 right⟩

private theorem Straight.before {xs : List Basic} (ok : Straight xs s)
    (placed : CodeAt code pc (xs.map Instr.basic))
    (tail : ReachableSafe code guestWords (pc + (xs.map Instr.basic).length) (run xs s)) :
    ReachableSafe code guestWords pc s := by
  induction xs generalizing pc s with
  | nil => simp only [List.map_nil,List.length_nil,Int.natCast_zero,Int.add_zero] at tail; exact tail
  | cons i is ih =>
    change CodeAt code pc ([.basic i] ++ is.map Instr.basic) at placed
    apply prior placed.left.one ok.1
    apply ih ok.2 placed.right
    rw [show pc + ([Instr.basic i].length : Int) + (is.map Instr.basic).length = pc + ((i :: is).map Instr.basic).length by
      simp; omega]
    exact tail

private theorem frame (e : Expr n b) {base sp : Nat} (s : MSt) (start : n ≤ base) :
    view n (run (e.expand base base sp).code s) = view n s := by
  have h := e.correct base base sp s start
  refine State.ext ?_ h.memory
  funext i
  exact h.frame i.val (.inl (by omega)) (.inl (by omega))

private theorem expand (e : Expr n b) (base dest sp : Nat) (start : n ≤ base)
    (ok : Bounded e (view n s)) : Straight (e.expand base dest sp).code s := by
  induction e generalizing base dest sp s with
  | reg => trivial
  | lit => exact ⟨trivial,trivial⟩
  | load x ih =>
    apply Straight.append (ih base base (sp+1) start ok.1)
    refine ⟨?_,trivial⟩
    rw [Safe,(x.correct base base (sp+1) s start).value]
    exact ok.2
  | bin x op y ihx ihy =>
    let l := x.expand base base sp
    let r := y.expand l.next l.next sp
    let u := run l.code s
    have left := x.correct base base sp s start
    have live : l.src < l.next := x.src_lt _ _ start
    have high : n ≤ l.next := by rw [show l.next = base + x.held from x.next_eq ..]; omega
    have same : view n u = view n s := frame x s start
    have right := y.correct l.next l.next sp u high
    have xok : Bounded x (view n s) := by cases op <;> exact ok.1
    have yok : Bounded y (view n u) := by
      rw [same]; cases op with
      | add => exact ok.2.1
      | sub => exact ok.2
    apply Straight.append ((ihx base base sp start xok).append (ihy l.next l.next sp high yok))
    rw [show run (l.code ++ r.code) s = run r.code u from List.foldl_append]
    cases op with
    | sub => exact ⟨trivial,trivial⟩
    | add =>
      refine ⟨?_,trivial⟩
      change (run r.code u).regs l.src + (run r.code u).regs r.src < 2^64
      rw [right.frame _ (.inl live) (.inl (Nat.ne_of_lt live)), left.value, right.value, same]
      exact ok.2.2

private theorem operands (a : Test n)
    (ok : Bounded a.lhs (view n s) ∧ Bounded a.rhs (view n s)) : Straight a.operands s := by
  have next : a.left.next = n + a.lhs.held := a.lhs.next_eq ..
  have same : view n (run a.left.code s) = view n s := frame a.lhs s (Nat.le_refl n)
  refine Straight.append (expand a.lhs n n 0 (Nat.le_refl _) ok.1) ?_
  apply expand a.rhs a.left.next a.left.next 0 (by omega)
  rw [same]; exact ok.2

private theorem line (l : Line n) (fit : Fits (view n s)) (ok : Checked l (view n s)) :
    Straight l.expand.code s := by
  cases l with
  | assign i e =>
    by_cases bare : e.held = 0
    · obtain ⟨r,rfl⟩ := e.bare bare
      rw [Line.copy]
      refine ⟨trivial,?_,trivial⟩
      simp only [execB,Safe,upd,ite_eq_right (Nat.ne_of_lt r.isLt)]
      exact fit.regs r
    · rw [Line.assign_computed _ _ bare]
      exact expand e n i.val 0 (Nat.le_refl _) ok
  | store addr e =>
    let pair : Test n := ⟨addr,.eq,e⟩
    apply Straight.append (operands pair ⟨ok.1,ok.2.1⟩)
    refine ⟨?_,trivial⟩
    change (run pair.operands s).regs pair.left.src < guestWords
    rw [(pair.operands_correct s).1]
    exact ok.2.2

theorem before_line {k : Nat} (l : Line n)
    (placed : CodeAt code k (l.expand.code.map Instr.basic))
    (fit : Fits (view n s)) (ok : Checked l (view n s))
    (tail : ReachableSafe code guestWords (↑(k + (NamedControl.Cmd.scalar l).width) : Int)
      (run l.expand.code s)) : ReachableSafe code guestWords k s := by
  rw [Int.natCast_add] at tail
  exact (line l fit ok).before placed tail

private theorem calculation {x y k : Nat} (cmp : Cmp) (a : x < k) (b : y < k)
    (fit : cmp.diff (s.regs x) (s.regs y) < 2^64) : Straight (cmp.calc k x y) s := by
  have both (h : s.regs x - s.regs y + (s.regs y - s.regs x) < 2^64) :
      Straight [.sub k x y, .sub (k+1) y x, .add k k (k+1)] s := by
    refine ⟨trivial,trivial,?_,trivial⟩
    simp only [Safe, execB, upd, Nat.ne_of_lt a, Nat.ne_of_lt b, Nat.ne_of_lt (Nat.lt_succ_self k),
      ite_false, ite_true]
    exact h
  cases cmp with
  | eq | ne => exact both fit
  | lt | ge | le | gt => exact ⟨trivial,trivial⟩

theorem before_edge {k dest : Nat} (placed : CodeAt code k [edge k dest])
    (tail : ReachableSafe code guestWords dest s) : ReachableSafe code guestWords k s := by
  apply prior (s := s) placed.one trivial
  simp only [edge,stepI]
  rw [show (k : Int) + (dest - (k : Int)) = dest by omega]
  exact tail

private theorem before_gate {k dest tmp : Nat} {inv : Bool}
    (placed : CodeAt code k (gate inv tmp ++ [edge (k + (gate inv tmp).length) dest]))
    (tail : ReachableSafe code guestWords
      (↑(if takes inv (s.regs tmp) then dest else k + (gate inv tmp).length + 1) : Int) s) :
    ReachableSafe code guestWords k s := by
  have jump := placed.right
  rw [← Int.natCast_add] at jump
  cases inv with
  | false =>
    have bz : CodeAt code k [.bz tmp 2] := placed.left
    apply prior (s := s) bz.one trivial
    by_cases zero : s.regs tmp = 0
    · simp [takes,zero,gate,stepI,Int.add_assoc] at tail ⊢
      exact tail
    · simp [takes,zero] at tail
      simpa [stepI,zero,gate] using before_edge jump tail
  | true =>
    have pair : CodeAt code k ([.bz tmp 2] ++ [.jmp 2]) := placed.left
    apply prior (s := s) pair.left.one trivial
    by_cases zero : s.regs tmp = 0
    · simp [takes,zero] at tail
      simpa [stepI,zero,gate] using before_edge jump tail
    · simp only [stepI,ite_eq_right zero]
      apply prior (s := s) pair.right.one trivial
      simp [takes,zero,gate,stepI,Int.add_assoc] at tail ⊢
      exact tail

theorem before_test (a : Test n) {k dest : Nat}
    (placed : CodeAt code k (a.fixed ++ [edge (k + a.fixed.length) dest]))
    (fit : Fits (view n s)) (ok : Bounded a.lhs (view n s) ∧ Bounded a.rhs (view n s))
    (tail : ∀ t, view n t = view n s → ReachableSafe code guestWords
      (↑(if a.holds (view n s) then dest else k + a.fixed.length + 1) : Int) t) :
    ReachableSafe code guestWords k s := by
  obtain ⟨start,liveA,liveB⟩ := a.live
  obtain ⟨left,right,same⟩ := a.operands_correct s
  have ar := a.cmp.calc_correct (run a.operands s) _ _ _ liveA liveB start
  have bound : a.cmp.diff ((run a.operands s).regs a.left.src)
      ((run a.operands s).regs a.right.src) < 2^64 := by
    rw [left,right]
    exact Nat.lt_of_le_of_lt (Cmp.diff_bound ..) (Nat.max_lt.mpr ⟨fit.eval ok.1, fit.eval ok.2⟩)
  have safe : Straight (a.operands ++ a.arith) s :=
    (operands a ok).append (calculation _ liveA liveB bound)
  rw [Test.fixed,List.length_append,← Nat.add_assoc,List.append_assoc] at placed
  apply safe.before placed.left
  rw [show run (a.operands ++ a.arith) s = run a.arith (run a.operands s) from List.foldl_append]
  have last := placed.right
  rw [← Int.natCast_add] at last ⊢
  apply before_gate last
  rw [Test.arith,ar.1,left,right,Cmp.test_eq]
  rw [Test.fixed,List.length_append,← Nat.add_assoc] at tail
  exact tail _ (ar.2.trans same)

end FormLang.Stage2.SimdGuest.Safety
