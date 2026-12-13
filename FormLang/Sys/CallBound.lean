import FormLang.Sys.Call

/-!
# Instruction-level stack bounds for recursive triangle numbers

`tri_isa` gives a final memory frame, which cannot rule out temporary stack
growth. `tri_peak` instead bounds register 2 after every `Steps` prefix,
including inside dispatch and between the store and increment of a push.
It measures allocated words by the next-free pointer, not a trace of addresses.

`Runs` checks the straight-line paths and branches under arbitrary placement.
`splitRun` inducts on the input, extending a certified descent and unwind by
one iteration each. Only the result and final memory frame use `tri_isa`.
-/
namespace FormLang.Sys.Call
open FormLang.Isa FormLang.Sys

/-- A machine run checked locally at every instruction boundary. -/
inductive Checked (P : MSt → Prop) (C : List Instr) : Int → MSt → Int → MSt → Cost Res → Prop where
  | refl {p s} : P s → Checked P C p s p s 0
  | step {p s i q t c r u d} : P s → fetch C p = some i → stepI i p s = (q,t,c) →
      Checked P C q t r u d → Checked P C p s r u (c + d)

namespace Checked
variable {P : MSt → Prop} {C : List Instr} {p q r : Int} {s t u : MSt} {c d : Cost Res}

theorem erase (h : Checked P C p s q t c) : Steps C p s q t c := by
  induction h with
  | refl => exact .refl
  | step _ hf he _ ih => exact .step hf he ih

theorem trans (h : Checked P C p s q t c) (g : Checked P C q t r u d) :
    Checked P C p s r u (c + d) := by
  induction h with
  | refl => rwa [Cost.zero_add]
  | step a b e _ ih => rw [Cost.add_assoc]; exact .step a b e (ih g)

theorem cast (h : Checked P C p s q t c) {p' q'} (a : p = p') (b : q = q') :
    Checked P C p' s q' t c := by subst a b; exact h

/-- No prefix length premise: determinism and a halted endpoint suffice. -/
theorem prefixes (h : Checked P C p s q t c) (halt : fetch C q = none)
    (run : Steps C p s r u d) : P u ∧ d ≤ c := by
  induction h generalizing d with
  | refl a =>
    cases run with
    | refl => exact ⟨a, Cost.le_refl _⟩
    | step hf _ _ => rw [halt] at hf; cases hf
  | step a hf he _ ih =>
    cases run with
    | refl => exact ⟨a, fun _ => Nat.zero_le _⟩
    | step hf' he' rest =>
      rw [hf] at hf'; cases hf'
      rw [he] at he'; cases he'
      obtain ⟨b,l⟩ := ih halt rest
      exact ⟨b, Cost.add_le_add (Cost.le_refl _) l⟩

theorem one {i : Instr} (hc : CodeAt C p [i]) (a : P s) (b : P (stepI i p s).2.1) :
    Checked P C p s (stepI i p s).1 (stepI i p s).2.1 (stepI i p s).2.2 := by
  have h := Checked.step a hc.one rfl (.refl (p := (stepI i p s).1) b)
  rwa [Cost.add_zero] at h
end Checked

/-- Local compiler rules for the fragment used by the dispatcher. -/
def Runs (P : MSt → Prop) (x : Stmt) (s t : MSt) (c : Cost Res) :=
  ∀ {C p}, CodeAt C p (compile x) → Checked P C p s (p + (compile x).length) t c

namespace Runs
variable {P : MSt → Prop} {s t u : MSt} {x y : Stmt} {c d : Cost Res} {r : Nat}

theorem basic {b : Basic} (a : P s) (e : P (execB b s)) :
    Runs P (.basic b) s (execB b s) (bcost b) := by
  intro C p hc
  exact (Checked.one hc a e).cast rfl (by simp [stepI, compile])

theorem seq (h : Runs P x s t c) (g : Runs P y t u d) : Runs P (.seq x y) s u (c+d) := by
  intro C p hc
  simp only [compile] at hc ⊢
  exact ((h hc.left).trans (g hc.right)).cast rfl (by simp; omega)

theorem zero (a : P s) (hz : s.regs r = 0) (h : Runs P x s t c) :
    Runs P (.ifz r x y) s t (brC + c) := by
  intro C p hc
  simp only [compile] at hc ⊢
  have hb := Checked.one hc.left.left.left a a
  simp only [stepI, hz, ite_true] at hb
  exact (hb.trans ((h hc.right).cast (by simp; omega) rfl)).cast rfl (by simp; omega)

theorem nz (a : P s) (b : P t) (hz : s.regs r ≠ 0) (h : Runs P y s t c) :
    Runs P (.ifz r x y) s t (brC + c + brC) := by
  intro C p hc
  simp only [compile] at hc ⊢
  have hb := Checked.one hc.left.left.left a a
  have hj := Checked.one hc.left.right b b
  simp only [stepI, hz, ite_false] at hb hj
  refine ((hb.trans ((h hc.left.left.right).cast ?_ rfl)).trans (hj.cast ?_ rfl)).cast rfl ?_
  · simp
  · simp; omega
  · simp; omega

private theorem iter {C p} (hc : CodeAt C p (compile (.whilenz r x)))
    (a : P s) (b : P t) (hz : s.regs r ≠ 0) (h : Runs P x s t c) :
    Checked P C p s p t (brC + c + brC) := by
  simp only [compile] at hc
  have hb := Checked.one hc.left.left a a
  have hj := Checked.one hc.right b b
  simp only [stepI, hz, ite_false] at hb hj
  refine (hb.trans ((h hc.left.right).cast ?_ rfl)).trans (hj.cast ?_ ?_)
  · simp
  · simp; omega
  · simp only [List.length_append, List.length_singleton]; push_cast; omega
end Runs

/-- A block certificate covers the compiled body at any placement, not just
its final stack pointer. `I` can remember frame contents at dispatch boundaries
while `P` must hold even during a partially completed push or pop. -/
def BlocksBounded (I P : MSt → Prop) (tag tmp : Nat) (bs : List Stmt) :=
  ∀ s k b u c, I s → s.regs tag = k+1 → bs[k]? = some b → Eval b (clr tmp s) u c →
    I u ∧ Runs P b (clr tmp s) u c

private theorem disp_checked {P : MSt → Prop} {tag tmp : Nat} (ne : tag ≠ tmp)
    (scratch : ∀ s v, P s → P {s with regs := upd s.regs tmp v}) :
    ∀ (bs : List Stmt) (k j : Nat) (s u : MSt) (b : Stmt) (c : Cost Res),
    P s → P u → s.regs tag = k+j → bs[j]? = some b → Runs P b (clr tmp s) u c →
    Runs P (disp tag tmp k bs) s u (dcost j c)
  | [], _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | head :: bs, k, j, s, u, b, c, ps, pu, hp, hb, run => by
    let m := execB (.sub tmp tag tmp) (execB (.li tmp k) s)
    have regs : m.regs = upd s.regs tmp j := by
      funext x; simp [m, execB, upd, ne, hp]; split <;> simp_all
    have pm : P m := scratch _ _ (scratch _ _ ps)
    have pre : Runs P (.seq (.basic (.li tmp k)) (.basic (.sub tmp tag tmp))) s m lisub :=
      Runs.seq (Runs.basic (b := .li tmp k) ps (scratch _ _ ps))
        (Runs.basic (b := .sub tmp tag tmp) (scratch _ _ ps) pm)
    cases j with
    | zero =>
      simp at hb; subst hb
      have eq : m = clr tmp s := by simp only [clr]; rw [← regs]; rfl
      exact Runs.seq pre (Runs.zero pm (by rw [regs]; simp [upd]) (eq ▸ run))
    | succ j =>
      simp at hb
      have eq : clr tmp m = clr tmp s := by
        simp only [clr]; rw [regs]; congr 1; funext x; simp [upd]; split <;> rfl
      have ih : Runs P (disp tag tmp (k+1) bs) m u (dcost j c) := disp_checked ne scratch bs (k+1) j m u b c pm pu
        (by rw [regs]; simp [upd,ne,hp]; omega) hb (eq ▸ run)
      exact Runs.seq pre (Runs.nz pm pu (by rw [regs]; simp [upd]) ih)

/-- Any terminating block derivation whose blocks respect a local bound
inherits it at every ISA prefix, including branch, test and back-edge PCs. -/
theorem BSteps.bounded {I P : MSt → Prop} {tag tmp : Nat} {bs : List Stmt}
    {s t : MSt} {c : Cost Res} (h : BSteps tag tmp bs s t c)
    (ne : tag ≠ tmp) (scratch : ∀ s v, P s → P {s with regs := upd s.regs tmp v})
    (weaken : ∀ s, I s → P s) (blocks : BlocksBounded I P tag tmp bs)
    (start : I s) (halt : t.regs tag = 0) :
    ∀ pc u d, Steps (compile (dispatch tag tmp bs)) 0 s pc u d → P u ∧ d ≤ c + brC := by
  suffices certified : Runs P (dispatch tag tmp bs) s t (c + brC) by
    intro pc u d prefixRun
    have all := certified (codeAt_self _)
    rw [Int.zero_add] at all
    exact all.prefixes (fetch_end _) prefixRun
  induction h with
  | refl =>
    intro C p hc
    simp only [dispatch, compile] at hc ⊢
    have hb := Checked.one hc.left.left (weaken _ start) (weaken _ start)
    simp only [stepI, halt, ite_true] at hb
    rw [Cost.zero_add]
    exact hb.cast rfl (by simp; omega)
  | @step s v t k b a d hp hb he _ ih =>
    obtain ⟨pv,body⟩ := blocks _ _ _ _ _ start hp hb he
    have one : Runs P (disp tag tmp 1 bs) s v (dcost k a) :=
      disp_checked ne scratch bs 1 k s v b a (weaken _ start) (weaken _ pv) (by omega) hb body
    intro C p hc
    rw [Cost.add_assoc _ d brC]
    exact (Runs.iter hc (weaken _ start) (weaken _ pv) (by omega) one).trans (ih pv halt hc)

/-- The next free stack word may equal the exclusive upper limit. -/
def InStack (lo hi : Nat) (s : MSt) := lo ≤ s.regs 2 ∧ s.regs 2 ≤ hi

private abbrev body := disp 3 4 1 triBlocks
private abbrev loopCode := compile (dispatch 3 4 triBlocks)

private theorem down {lo hi n : Nat} {s : MSt} (l : lo ≤ s.regs 2) (h : s.regs 2 + 2 ≤ hi)
    (arg : s.regs 0 = n+1) (tag : s.regs 3 = 1) :
    ∃ t, Runs (InStack lo hi) body s t (dcost 0 (brC +
      (((bcost (.st 0 0) + (bcost (.li 0 0) + bcost (.add 0 0 0))) + lisub) +
      ((bcost (.li 0 0) + (bcost (.st 0 0) + (bcost (.li 0 0) + bcost (.add 0 0 0)))) +
      bcost (.li 0 0))) + brC)) ∧
      t.regs 2 = s.regs 2 + 2 ∧ t.regs 0 = n ∧ t.regs 3 = 1 ∧
      ∀ j, t.mem j = if j = s.regs 2 + 1 then 2 else if j = s.regs 2 then n+1 else s.mem j := by
  refine ⟨_, Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.zero ?_ ?_ (Runs.nz ?_ ?_ ?_
    (Runs.seq (Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)))
      (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)))
      (Runs.seq (Runs.seq (Runs.basic ?_ ?_)
        (Runs.seq (Runs.basic ?_ ?_) (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_))))
        (Runs.basic ?_ ?_))))), ?_⟩
  all_goals simp [InStack, execB, upd, arg, tag] <;> omega

private theorem base {lo hi : Nat} {s : MSt} (l : lo < s.regs 2) (h : s.regs 2 ≤ hi)
    (arg : s.regs 0 = 0) (tag : s.regs 3 = 1) :
    ∃ t, Runs (InStack lo hi) body s t (dcost 0 (brC + (bcost (.li 1 0) +
      (lisub + bcost (.ld 0 0))))) ∧ t.regs 2 = s.regs 2 - 1 ∧
      t.regs 3 = s.mem (s.regs 2 - 1) ∧ t.mem = s.mem := by
  refine ⟨_, Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.zero ?_ ?_
    (Runs.zero ?_ ?_ (Runs.seq (Runs.basic ?_ ?_)
      (Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.basic ?_ ?_))))), ?_⟩
  all_goals simp [InStack, execB, upd, arg, tag] <;> omega

private theorem up {lo hi : Nat} {s : MSt} (l : lo + 2 ≤ s.regs 2) (h : s.regs 2 ≤ hi)
    (tag : s.regs 3 = 2) :
    ∃ t, Runs (InStack lo hi) body s t (dcost 1 ((lisub + bcost (.ld 0 0) +
      bcost (.add 0 0 0)) + (lisub + bcost (.ld 0 0)))) ∧ t.regs 2 = s.regs 2 - 2 ∧
      t.regs 3 = s.mem (s.regs 2 - 2) ∧ t.mem = s.mem := by
  refine ⟨_, Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.nz ?_ ?_ ?_
    (Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.zero ?_ ?_
      (Runs.seq (Runs.seq (Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_))
        (Runs.basic ?_ ?_)) (Runs.basic ?_ ?_))
        (Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)) (Runs.basic ?_ ?_)))))), ?_⟩
  all_goals simp [InStack, execB, upd, tag, Nat.sub_sub] <;> omega

/-- Split at entry to the base case. The left segment contains only descent,
    the right segment pops the base tag and unwinds all continuations. -/
private theorem splitRun {C p} (hc : CodeAt C p loopCode) (lo hi : Nat) :
    ∀ (n : Nat) (s : MSt), lo < s.regs 2 → s.regs 2 + 2*n ≤ hi →
    s.regs 0 = n → s.regs 3 = 1 →
    ∃ m t a b, Checked (InStack lo hi) C p s p m a ∧ Checked (InStack lo hi) C p m p t b ∧
      a + b = triCost n ∧ m.regs 2 = s.regs 2 + 2*n ∧ t.regs 2 = s.regs 2 - 1 ∧
      t.regs 3 = s.mem (s.regs 2 - 1) ∧ ∀ j, j < s.regs 2 → t.mem j = s.mem j
  | 0, s, l, h, arg, tag => by
    obtain ⟨t, run, sp, ret, mem⟩ := base (hi := hi) l (by omega) arg tag
    have a : InStack lo hi s := by unfold InStack; omega
    have b : InStack lo hi t := by unfold InStack; omega
    refine ⟨s,t,0,cBase,.refl a,Runs.iter hc a b (by omega) run, Cost.zero_add _,
      by simp, sp, ret, ?_⟩
    simp [mem]
  | n+1, s, l, h, arg, tag => by
    obtain ⟨v, rd, sp, av, tv, mv⟩ := down (lo := lo) (hi := hi) (by omega) (by omega) arg tag
    obtain ⟨m,w,a,b,ra,rb,cost,peak,sw,tw,mw⟩ := splitRun hc lo hi n v (by omega) (by omega) av tv
    have tag2 : w.regs 3 = 2 := by rw [tw, sp, mv]; simp
    obtain ⟨t,ru,st,tt,mt⟩ := up (lo := lo) (hi := hi) (by omega) (by omega) tag2
    have d : Checked (InStack lo hi) C p s p v cDown :=
      Runs.iter hc (by unfold InStack; omega) (by unfold InStack; omega) (by omega) rd
    have u : Checked (InStack lo hi) C p w p t cUp :=
      Runs.iter hc (by unfold InStack; omega) (by unfold InStack; omega) (by omega) ru
    refine ⟨m,t,_,_,d.trans ra,rb.trans u,?_,by omega,by omega,?_,?_⟩
    · simp only [triCost, ← cost, Cost.add_assoc]
    · rw [tt, show w.regs 2 - 2 = s.regs 2 - 1 by omega, mw _ (by omega), mv,
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro j hj
      rw [mt, mw _ (by omega), mv, ite_eq_right (by omega), ite_eq_right (by omega)]

abbrev triImage := compile (gen triProg)

/-- Includes the initial call and the dispatcher's terminating branch. -/
def total (n : Nat) := mk (16 + 33*n) (1 + 2*n) (1 + 2*n) (5 + 10*n) 0

private def callCost := bcost (.li 0 0) + (bcost (.st 0 0) +
  (bcost (.li 0 0) + bcost (.add 0 0 0))) + bcost (.li 0 0)

private theorem start (s : MSt) :
    ∃ v, Runs (InStack (s.regs 2) (s.regs 2 + 2*s.regs 0 + 1)) (callS 2 4 3 1 0) s v
      callCost ∧ v.regs 2 = s.regs 2 + 1 ∧ v.regs 0 = s.regs 0 ∧
      v.regs 3 = 1 ∧ v.mem (s.regs 2) = 0 := by
  refine ⟨_, Runs.seq (Runs.seq (Runs.basic ?_ ?_) (Runs.seq (Runs.basic ?_ ?_)
    (Runs.seq (Runs.basic ?_ ?_) (Runs.basic ?_ ?_)))) (Runs.basic ?_ ?_), ?_⟩
  all_goals simp [InStack, execB, upd] <;> omega

private theorem exitLoop {C p lo hi s} (hc : CodeAt C p loopCode)
    (a : InStack lo hi s) (hz : s.regs 3 = 0) :
    Checked (InStack lo hi) C p s (p + loopCode.length) s brC := by
  unfold loopCode dispatch at hc ⊢
  rw [compile] at hc ⊢
  have hb := Checked.one hc.left.left a a
  simp only [stepI, hz, ite_true] at hb
  exact hb.cast rfl (by simp; omega)

/-- Exact peak for *all instruction prefixes*, not just block boundaries.
The peak is attained on the way to the same halting state, and equals the
whole run's store count. The memory postcondition alone would not imply it. -/
theorem tri_peak (s : MSt) :
    let n := s.regs 0
    let sp := s.regs 2
    (∀ pc u c, Steps triImage 0 s pc u c → sp ≤ u.regs 2 ∧ u.regs 2 ≤ sp + 2*n + 1 ∧
      c ≤ total n) ∧
    ∃ pc m t a b, Steps triImage 0 s pc m a ∧ Steps triImage pc m triImage.length t b ∧
      a + b = total n ∧ m.regs 2 = sp + 2*n + 1 ∧ m.regs 2 = sp + (total n).get .store ∧
      t.regs 2 = sp ∧ t.regs 1 = tri n ∧ ∀ j, (j < sp ∨ sp + 2*n + 1 ≤ j) → t.mem j = s.mem j := by
  dsimp only
  have hc : CodeAt triImage 0 (compile (callS 2 4 3 1 0) ++ loopCode) := codeAt_self _
  obtain ⟨v, rv, sv, av, tv, mv⟩ := start s
  obtain ⟨m,t,a,b,ra,rb,cost,peak,st,tt,_⟩ := splitRun hc.right (s.regs 2)
    (s.regs 2 + 2*s.regs 0 + 1) (s.regs 0) v (by omega) (by omega) av tv
  have halt : t.regs 3 = 0 := by rw [tt, sv]; simpa using mv
  have left := (rv hc.left).trans ra
  have right := (rb.trans (exitLoop hc.right (by unfold InStack; omega) halt)).cast rfl
    (show _ = (triImage.length : Int) from rfl)
  have full := left.trans right
  have eq : callCost + a + (b + brC) = total (s.regs 0) := by
    rw [Cost.add_assoc, ← Cost.add_assoc a, cost, triCost_eq]
    apply cost_ext <;> simp [total, callCost, bcost, brC, mk] <;> omega
  rw [eq] at full
  obtain ⟨z, run, res, mem⟩ := tri_isa s
  obtain ⟨rfl, _⟩ := Steps.det (fetch_end _) full.erase run
  refine ⟨fun pc u c h => ?_, _,m,t,_,_,left.erase,right.erase,eq,by omega,?_,by omega,res,mem⟩
  · obtain ⟨⟨l,h'⟩,le⟩ := full.prefixes (fetch_end _) h
    exact ⟨l,h',le⟩
  · simp [total, mk]; omega

end FormLang.Sys.Call
