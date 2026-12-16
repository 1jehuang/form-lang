import FormLang.Stage2.LogicRadixGuestFrame
import FormLang.Stage2.LogicTacticGuest

/-! From the script handoff to the first `read_formula`. `begin` clears
exactly two private roots. Live name roots come from the lexer through the
script frame. No branch, public row, private list row or unissued name
root is assumed clean. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

structure Initialized (addr : Names) (s t : St) : Prop where
  inv : Inv addr t (fun _ _ => 0)
  key : ∀ {w}, addr w ≠ 0 → t.mem (addr w+3) = LogicSource.keywordKey w
  mode : t.regs R.mode = 0
  variableId : t.regs R.variableId = s.regs R.variableId
  indices : t.regs R.indices = s.regs R.indices
  out : t.regs R.out = s.regs R.out
  first : t.mem 5002 = s.regs R.out
  found : t.mem 5004 = 0
  count : t.mem 1048576 = s.regs R.n
  keep : ∀ i, 1048577 ≤ i → i < 5000000 → t.mem i = s.mem i

private structure Filled (s t : St) : Prop where
  powers : Powers t.mem
  heap : t.regs R.heap = 10000000
  n : t.regs R.n = 0
  mode : t.regs R.mode = 0
  variableId : t.regs R.variableId = s.regs R.variableId
  indices : t.regs R.indices = s.regs R.indices
  out : t.regs R.out = s.regs R.out
  frame : ∀ j, (j < 5011 ∨ 5033 < j) → t.mem j = s.mem j

variable {old s t : St} {addr : Names} {ts : LogicSource.Tokens} {ind : Option Nat}
  {steps : List LogicCheck.Tactic} {i : Nat}

private def tick (s : St) :=
  let p := s.regs R.bit
  let last := s.mem (p-1)
  setReg (store s p (last+last)) R.bit (p+1)

private theorem tick.words (bit : s.regs R.bit = 5010+i) (lo : 1 ≤ i)
    (pw : ∀ j, j < i → s.mem (5010+j) = 2^j) :
    ∀ j, j < i+1 → (tick s).mem (5010+j) = 2^j := by
  intro j hj
  change Isa.upd s.mem (s.regs R.bit) (s.mem (s.regs R.bit-1) + s.mem (s.regs R.bit-1)) _ = _
  rw [bit]
  by_cases eq : j = i
  · subst j
    unfold Isa.upd
    rw [ite_eq_left rfl,show 5010+i-1 = 5010+(i-1) by omega,pw _ (by omega),← Nat.mul_two,
      ← Nat.pow_succ,show (i-1).succ = i by omega]
  · exact (ite_eq_right (show 5010+j ≠ 5010+i by omega)).trans (pw j (by omega))

private theorem tick.frame (bit : s.regs R.bit = 5010+i) (lo : 1 ≤ i) (hi : i ≤ 23)
    (j : Nat) (out : j < 5011 ∨ 5033 < j) : (tick s).mem j = s.mem j :=
  ite_eq_right (show j ≠ s.regs R.bit by omega)

private def finish (s : St) := setReg (setReg (setReg s R.heap 10000000) R.n 0) R.mode 0

private theorem powers_run (remaining : Nat) (bit : s.regs R.bit = 5010+i) (lo : 1 ≤ i)
    (sum : i+remaining = 23) (pw : ∀ j, j < i → s.mem (5010+j) = 2^j) :
    ∃ t, Run B.powers s B.read_formula t ∧ Filled s t := by
  induction remaining generalizing s i with
  | zero =>
    have done : ¬s.regs R.bit+1 ≤ 5033 := by omega
    have powers := tick.words bit lo pw
    rw [show i+1 = 24 by omega] at powers
    exact ⟨finish (tick s),.store (.assign (.no (decide_eq_false done)
      (.assign (.assign (.assign (.label .refl)))))),powers,rfl,rfl,rfl,rfl,rfl,rfl,
      tick.frame bit lo (by omega)⟩
  | succ r ih =>
    have more : s.regs R.bit+1 ≤ 5033 := by omega
    have path : Run B.powers s B.powers (tick s) :=
      .store (.assign (.yes (decide_eq_true more) .refl))
    have next : (tick s).regs R.bit = 5010+(i+1) := by change s.regs R.bit+1 = _; omega
    obtain ⟨t,tail,post⟩ := ih next (by omega) (by omega) (tick.words bit lo pw)
    exact ⟨t,path.trans tail,post.powers,post.heap,post.n,post.mode,post.variableId,
      post.indices,post.out,fun j outside => (post.frame j outside).trans
        (tick.frame bit lo (by omega) j outside)⟩

private def seed (s : St) :=
  let t := store (store s 1048576 (s.regs R.n)) 5002 (s.regs R.out)
  let t := store (store t 5003 1550000) 5004 0
  let t := store (store t 5000001 0) 5000002 0
  setReg (store t 5010 1) R.bit 5011

private theorem seed_run (s : St) : Run B.begin_frame s B.powers (seed s) :=
  .store (.store (.store (.store (.store (.store (.store (.assign (.label .refl))))))))

private theorem seed_frame (s : St) (j : Nat)
    (outside : j = 524286 ∨ j = 524287 ∨ 1048577 ≤ j ∧ (j < 5000000 ∨ 5000002 < j)) :
    (seed s).mem j = s.mem j := by
  have lo : 5010 < j := by omega
  have ne : j ≠ 1048576 := by omega
  have a : j ≠ 5000001 := by omega
  have b : j ≠ 5000002 := by omega
  simp only [seed,store,setReg,Isa.upd,ite_eq_right ne,ite_eq_right a,ite_eq_right b,
    ite_eq_right (show j ≠ 5002 by omega),ite_eq_right (show j ≠ 5003 by omega),
    ite_eq_right (show j ≠ 5004 by omega),ite_eq_right (Nat.ne_of_gt lo)]

private theorem seed_fill (s : St) : ∃ t, Run B.begin_frame s B.read_formula t ∧ Filled (seed s) t := by
  have pw : ∀ j, j < 1 → (seed s).mem (5010+j) = 2^j := by
    intro j lo; rw [show j = 0 by omega]; rfl
  obtain ⟨t,path,done⟩ := powers_run 22 (i := 1) rfl (by decide) (by decide) pw
  exact ⟨t,(seed_run s).trans path,done⟩

private theorem init_inv (pre : Tactics.Prepared old addr s ts ind steps)
    (done : Filled (seed s) t) : Inv addr t (fun _ _ => 0) := by
  have first : t.mem 5002 = s.regs R.out := done.frame _ (.inl (by decide))
  have lists : t.mem 5003 = 1550000 := done.frame _ (.inl (by decide))
  have out : t.regs R.out = s.regs R.out := done.out
  have none (p : Nat) : ¬(Public t p ∨ Private t p) := by
    unfold Public Private Row; omega
  refine ⟨?_,⟨?_,⟨0,?_,?_⟩,?_,?_,?_⟩,?_,done.powers,fun bad => (bad rfl).elim,
    fun {p} r => (none p r).elim,?_⟩
  · intro w live
    have := pre.mem.dict.bounds live
    omega
  · rw [first,pre.regs.out]; have := pre.mem.bound; omega
  · rw [first,out]; rfl
  · rw [done.n,Nat.zero_mul]
  · rw [done.n]; decide
  · rw [lists]; decide
  · rw [done.heap]; decide
  · rw [done.frame _ (.inr (by decide)),done.frame 524287 (.inr (by decide)),
      seed_frame s 524286 (.inl rfl),seed_frame s 524287 (.inr (.inl rfl))]
    exact pre.mem.pending
  · refine ⟨fun _ => 0,fun a root => .inl ⟨?_,fun _ => rfl⟩⟩
    rw [done.frame _ (.inr (by omega))]
    cases root with
    | unit | head => rfl
    | name live =>
      have := pre.mem.dict.bounds live
      rw [seed_frame _ _ (by omega)]; exact pre.mem.root live
    | formula r => exact (none _ (.inl r)).elim
    | list r => exact (none _ (.inr r)).elim

/-- No premise about RAM beyond the script's own handoff. -/
theorem begin_run (pre : Tactics.Prepared old addr s ts ind steps) :
    ∃ t, Run B.begin_frame s B.read_formula t ∧ Initialized addr s t := by
  obtain ⟨t,path,done⟩ := seed_fill s
  have keep (j : Nat) (lo : 1048577 ≤ j) (hi : j < 5000000) : t.mem j = s.mem j :=
    (done.frame j (.inr (by omega))).trans (seed_frame s j (by omega))
  refine ⟨t,path,init_inv pre done,?_,done.mode,done.variableId,done.indices,done.out,
    done.frame _ (.inl (by decide)),done.frame _ (.inl (by decide)),done.frame _ (.inr (by decide)),keep⟩
  intro w live
  have := pre.mem.dict.bounds live
  exact (keep _ (by omega) (by omega)).trans (pre.mem.key live)

end FormLang.Stage2.LogicParserGuest.Radix
