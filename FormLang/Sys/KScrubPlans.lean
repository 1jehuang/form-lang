import FormLang.Backend.X64Scrub

/-!
A fixed even-length competitor for KScrub. The pair count is staged, not
read from r1. Compare at r1 = 2*pairs. No change to the installed reset.
-/
namespace FormLang.Sys.KScrub.Plans
open Isa Sys ByteMem Backend.X64

/-- Two consecutive store/increment steps share one decrement and back edge. -/
def paired (pairs : Nat) : Sys Unit := do
  let one ← imm 1
  let zero ← imm 0
  let left ← imm pairs
  let p ← add (arg 0) zero
  whileNz left do
    store p zero
    setAdd p p one
    store p zero
    setAdd p p one
    setSub left left one

private def setup (n : Nat) : Stmt :=
  .seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.li 18 n)))
    (.basic (.add 19 0 17))
private def step : Stmt := .seq (.basic (.st 19 17)) (.basic (.add 19 19 16))
private def body : Stmt :=
  .seq (.seq (.seq step (.basic (.st 19 17))) (.basic (.add 19 19 16)))
    (.basic (.sub 18 18 16))
private theorem code (n : Nat) : gen (paired n) = .seq (setup n) (.whilenz 18 body) := rfl

def pairedCost (n : Nat) : Cost Res := mk (5 + 7*n) 0 (2*n) (2*n + 1) 0

private theorem cost (n : Nat) : pairedCost n =
    scost (setup n) + (nsm n (brC + scost body + brC) + brC) := by
  apply cost_ext <;> simp [pairedCost, nsm_get, scost, bcost, brC, mk, setup, body, step] <;> omega

private structure Inv (s : MSt) (n k : Nat) (t : MSt) : Prop where
  bound : k ≤ n
  one : t.regs 16 = 1
  zero : t.regs 17 = 0
  left : t.regs 18 = k
  ptr : t.regs 19 = s.regs 0 + 2*(n-k)
  frame : Preserved s t
  mem : Cleared s t (2*(n-k))

private theorem advance {s t : MSt} {n k : Nat} (h : Inv s n (k+1) t) :
    Inv s n k (srun body t) := by
  have hb := h.bound
  constructor
  · omega
  · exact h.one
  · exact h.zero
  · simp [body, step, srun, execB, upd, h.one, h.left]
  · simp [body, step, srun, execB, upd, h.one, h.ptr]; omega
  · intro i hi
    simp [body, step, srun, execB, upd, show i ≠ 18 by omega, show i ≠ 19 by omega, h.frame i hi]
  · intro j
    simp [body, step, srun, execB, upd, h.ptr, h.one, h.zero, h.mem j]
    repeat' split
    all_goals first | rfl | omega

private theorem guarded (s : MSt) (n : Nat) {g : Basic → MSt → Prop}
    (init : GOk g (setup n) s) (safe : ∀ k t, Inv s n (k+1) t → GOk g body t) :
    ∃ u, GEval g (gen (paired n)) s u (pairedCost n) ∧ Cleared s u (2*n) ∧ Preserved s u := by
  have start : Inv s n n (srun (setup n) s) := by
    constructor
    · exact Nat.le_refl _
    · rfl
    · rfl
    · rfl
    · simp [setup, srun, execB, upd]
    · intro i hi
      simp [setup, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega,
        show i ≠ 18 by omega, show i ≠ 19 by omega]
    · intro j
      rw [ite_eq_right (by omega)]
      rfl
  obtain ⟨u, he, hu⟩ := gwhile_exact (g := g) (r := 18) (body := body) (c := scost body)
    (Inv s n) (fun _ h => h.left) (fun k t h =>
      ⟨by rw [h.left]; omega, _, gstraight _ _ (safe k t h), advance h⟩) _ _ start
  rw [code, cost]
  exact ⟨u, .seq (gstraight _ _ init) he, hu.mem, hu.frame⟩

theorem paired_spec (s : MSt) (n : Nat) :
    ∃ u, Eval (gen (paired n)) s u (pairedCost n) ∧ Cleared s u (2*n) ∧ Preserved s u := by
  obtain ⟨u, he, hm, hf⟩ := guarded s n (g := fun _ _ => True)
    (by simp [GOk, setup]) (by intros; simp [GOk, body, step])
  exact ⟨u, he.eval, hm, hf⟩

theorem paired_isa (s : MSt) (n : Nat) :
    ∃ u, Steps (compile (gen (paired n))) 0 s (compile (gen (paired n))).length u (pairedCost n) ∧
      Cleared s u (2*n) ∧ Preserved s u := by
  obtain ⟨u, he, hm, hf⟩ := paired_spec s n
  exact ⟨u, sys_correct (paired n) he, hm, hf⟩

/-- Arbitrary completed runs on the same input agree on the entire memory. -/
theorem equivalent {s t u : MSt} {n : Nat} {c d : Cost Res} (len : s.regs 1 = 2*n)
    (old : Eval (gen scrub) s t c) (new : Eval (gen (paired n)) s u d) :
    t.mem = u.mem ∧ Preserved s u ∧ c = scrubCost (2*n) ∧ d = pairedCost n := by
  obtain ⟨v, hv, hm, hf⟩ := paired_spec s n
  obtain ⟨rfl, rfl⟩ := Eval.det new hv
  obtain ⟨hc, ht, _⟩ := result old
  rw [len] at ht hc
  exact ⟨funext fun j => (ht j).trans (hm j).symm, hf, hc, rfl⟩

/-- Form instruction and branch savings, with no extra data traffic. -/
theorem cheaper {n : Nat} (pos : 0 < n) :
    (pairedCost n).get .instr < (scrubCost (2*n)).get .instr ∧
    (pairedCost n).get .branch < (scrubCost (2*n)).get .branch ∧
    (pairedCost n).get .load = (scrubCost (2*n)).get .load ∧
    (pairedCost n).get .store = (scrubCost (2*n)).get .store ∧
    (pairedCost n).get .flush = (scrubCost (2*n)).get .flush := by
  simp [pairedCost, scrubCost, mk]; omega

/-- Actual direct-map x86 lowering, excluding the SysV wrapper. -/
def image (n : Nat) : List XInstr := [
  .movI 0 1, .movI 10 0, .movI 11 n, .lea 3 7 10,
  .test 11, .jz 13, .leaS 14 15 3, .st 14 10, .lea 3 3 0,
  .leaS 14 15 3, .st 14 10, .lea 3 3 0,
  .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14, .jmp (-13), .ret]

private theorem immediate {n : Nat} (h : n < W) : Backend.X64.lowerB (.li 18 n) = .ok [.movI 11 n] := by
  simp only [Backend.X64.lowerB, show ¬n ≥ W64 from Nat.not_le.mpr h, ↓reduceIte]
  rfl

private theorem len_setup {n : Nat} (h : n < W) : xs (setup n) = 4 := by
  simp only [xs, setup, compile, List.cons_append, List.nil_append, List.map_cons, xLen, immediate h]
  rfl

theorem lowers {n : Nat} (h : n < W) : lowerA (compile (gen (paired n))) = .ok (image n) := by
  simp only [code, setup, body, step, compile, List.cons_append, List.nil_append, lowerA,
    lowerFrom, lowerI, immediate h, tgt, start, List.map_take, List.map_cons, xLen]
  rfl

private theorem safe_body {s t : MSt} {n k : Nat} {E : Env}
    (a : Scrub.Arena E (s.regs 0) (2*n)) (h : Inv s n (k+1) t) : GOk (SafeG E) body t := by
  have hb := h.bound
  have fit := a.bound
  have w0 := a.win (2*(n-(k+1))) (by omega)
  have w1 := a.win (2*(n-(k+1))+1) (by omega)
  rw [← Nat.add_assoc] at w1
  simp [GOk, body, step, srun, execB, upd, SafeG, Safe, h.one, h.ptr, w0, w1]
  omega

/-- Like `Scrub.execute`, counts to (not through) RET. The same arena
precondition suffices, including representability of the one-past pointer. -/
theorem execute {E : Env} {s : MSt} {t : XSt} {n : Nat} (h : Rel E s t)
    (a : Scrub.Arena E (s.regs 0) (2*n)) :
    ∃ u v, XSteps (image n) 0 t 18 v (14*n+6) ∧ Rel E u v ∧
      Cleared s u (2*n) ∧ Preserved s u ∧ fetchX (image n) 18 = some .ret := by
  have fit := a.bound
  have hn : n < W := by omega
  obtain ⟨u, he, hm, hf⟩ := guarded s n (g := SafeG E)
    (by simp [GOk, setup, SafeG, Safe, srun, execB, upd]; omega) (fun _ _ => safe_body a)
  have hp := lowers hn
  rw [code] at hp he
  obtain ⟨k, ek, v, x, r, f⟩ := x64_run_loop rfl rfl hp he h
  have hk : k = n := by
    have := congrArg (fun c => c.get .branch) ek
    simp [pairedCost, nsm_get, scost, bcost, brC, mk, setup, body, step] at this
    omega
  have pc : start (compile (.seq (setup n) (.whilenz 18 body)))
      (compile (.seq (setup n) (.whilenz 18 body))).length = 18 := by
    simp only [start, List.take_length, setup, body, step, compile, List.cons_append,
      List.nil_append, List.map_cons, xLen, immediate hn]
    rfl
  rw [pc, len_setup hn, show xs body = 11 by rfl, hk,
    show 4 + (n * (11 + 3) + 2) = 14*n+6 by omega] at x
  exact ⟨u,v,x,r,hm,hf,rfl⟩

/-- Compare executions from the same represented state. Rel relates each
result to its own abstract state. Scratch registers need not agree. -/
theorem beats_scrub {E : Env} {s : MSt} {t : XSt} {n : Nat} (h : Rel E s t)
    (a : Scrub.Arena E (s.regs 0) (s.regs 1)) (len : s.regs 1 = 2*n) (pos : 0 < n) :
    ∃ x y u v, XSteps Scrub.image 0 t 15 x (11*s.regs 1+6) ∧
      XSteps (image n) 0 t 18 y (14*n+6) ∧ Rel E u x ∧ Rel E v y ∧
      u.mem = v.mem ∧ Preserved s u ∧ Preserved s v ∧ 14*n+6 < 11*s.regs 1+6 := by
  obtain ⟨u,x,hx,rx,mx,fx,_⟩ := Scrub.execute h a
  rw [len] at a mx
  obtain ⟨v,y,hy,ry,my,fy,_⟩ := execute h a
  exact ⟨x,y,u,v,hx,hy,rx,ry,funext fun j => (mx j).trans (my j).symm,fx,fy,by omega⟩

/-- Size of the successfully encoded SysV function at GP zero. -/
def wrappedBytes (p : Sys Unit) : Except String Nat := do
  let code ← fnCode (compile (gen p)) 0
  return (← encodeAll code).size

/-- At GP 0 the 1024-word specialization trades 17 additional bytes of
wrapped text for 4096 fewer retired core instructions. No cycle claim. -/
theorem reset_tradeoff : wrappedBytes scrub = .ok 100 ∧ wrappedBytes (paired 512) = .ok 117 ∧
    (scrubCost 1024).get .instr = 5125 ∧ (pairedCost 512).get .instr = 3589 ∧
    11*1024+6 = 11270 ∧ 14*512+6 = 7174 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end FormLang.Sys.KScrub.Plans
