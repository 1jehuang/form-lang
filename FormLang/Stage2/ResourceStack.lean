import FormLang.Stage2.Resource

/-! Stack high water during the actual stage-1 work loop. We track both sides
of every basic operation, not just the worklist at the loop head. -/
namespace FormLang.Stage2.Resource
open Isa Front SelfHost SelfHost.Stage1

/-- An execution with a state predicate checked at each primitive boundary.
There is deliberately no rule for opaque raw assembly. -/
inductive Checked (P : MSt → Prop) : Stmt → MSt → MSt → Prop where
  | basic {b x} : P x → P (execB b x) → Checked P (.basic b) x (execB b x)
  | seq {s t x y z} : Checked P s x y → Checked P t y z → Checked P (.seq s t) x z
  | ifz_z {r s t x y} : x.regs r = 0 → Checked P s x y → Checked P (.ifz r s t) x y
  | ifz_nz {r s t x y} : x.regs r ≠ 0 → Checked P t x y → Checked P (.ifz r s t) x y
  | w_z {r s x} : x.regs r = 0 → P x → Checked P (.whilenz r s) x x
  | w_nz {r s x y z} : x.regs r ≠ 0 → Checked P s x y →
      Checked P (.whilenz r s) y z → Checked P (.whilenz r s) x z

theorem Checked.eval {P : MSt → Prop} {s x y} (h : Checked P s x y) : ∃ c, Eval s x y c := by
  induction h with
  | basic => exact ⟨_,.basic⟩
  | w_z h => exact ⟨_,.w_z h⟩
  | ifz_z h _ i => obtain ⟨_,e⟩ := i; exact ⟨_,.ifz_z h e⟩
  | ifz_nz h _ i => obtain ⟨_,e⟩ := i; exact ⟨_,.ifz_nz h e⟩
  | seq _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.seq a b⟩
  | w_nz h _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.w_nz h a b⟩

/-- The pop block only decreases r8. All other work-loop instructions only
increase it. The output pointer r9 is monotone in both blocks. -/
private def monotoneB (up : Bool) : Basic → Bool
  | .li d _ | .ld d _ | .ldw _ d _ => d != 8 && d != 9
  | .add d a _ => (d != 8 || (up && a == 8)) && (d != 9 || a == 9)
  | .sub d a _ => (d != 8 || (!up && a == 8)) && d != 9
  | _ => true

private def monotone (up : Bool) : Stmt → Bool
  | .basic b => monotoneB up b
  | .seq a b | .ifz _ a b => monotone up a && monotone up b
  | .whilenz _ a => monotone up a
  | .asm _ => false

private def Ordered (up : Bool) (x y : MSt) : Prop :=
  (if up then x.regs 8 ≤ y.regs 8 else y.regs 8 ≤ x.regs 8) ∧ x.regs 9 ≤ y.regs 9

private theorem orderedB (up : Bool) (b : Basic) (x : MSt) (h : monotoneB up b) :
    Ordered up x (execB b x) := by
  cases b <;> cases up <;> simp [Ordered,monotoneB,execB,upd] at h ⊢ <;>
    (repeat' split) <;> simp_all

/-- A rectangle in the (stack cursor, output cursor) plane. -/
def InBounds (sb top last : Nat) (x : MSt) : Prop :=
  sb ≤ x.regs 8 ∧ x.regs 8 ≤ top ∧ OUT ≤ x.regs 9 ∧ x.regs 9 ≤ last

private def Ramp (up : Bool) (s : Stmt) (x y : MSt) : Prop :=
  Ordered up x y ∧ ∀ sb top last, InBounds sb top last x → InBounds sb top last y →
    Checked (InBounds sb top last) s x y

private theorem combine {up s t u x y z} (i : Ramp up s x y) (j : Ramp up t y z)
    (join : ∀ P, Checked P s x y → Checked P t y z → Checked P u x z) : Ramp up u x z := by
  have a := i.1
  have b := j.1
  constructor
  · cases up <;> simp [Ordered] at * <;> omega
  intro sb top last hx hz
  have hy : InBounds sb top last y := by
    cases up <;> simp [Ordered,InBounds] at a b hx hz ⊢ <;> omega
  exact join _ (i.2 _ _ _ hx hy) (j.2 _ _ _ hy hz)

private theorem ramp {s x y c} (e : Eval s x y c) (up : Bool) (h : monotone up s) :
    Ramp up s x y := by
  induction e with
  | basic => exact ⟨orderedB _ _ _ h,fun _ _ _ a b => .basic a b⟩
  | seq _ _ i j =>
    simp only [monotone,Bool.and_eq_true] at h
    exact combine (i h.1) (j h.2) (fun _ => Checked.seq)
  | ifz_z z _ i =>
    simp only [monotone,Bool.and_eq_true] at h
    exact ⟨(i h.1).1,fun _ _ _ a b => .ifz_z z ((i h.1).2 _ _ _ a b)⟩
  | ifz_nz z _ i =>
    simp only [monotone,Bool.and_eq_true] at h
    exact ⟨(i h.2).1,fun _ _ _ a b => .ifz_nz z ((i h.2).2 _ _ _ a b)⟩
  | w_z z => exact ⟨by simp [Ordered],fun _ _ _ a _ => .w_z z a⟩
  | w_nz z _ _ i j => exact combine (i h) (j h) (fun _ => Checked.w_nz z)
  | asm => contradiction


private theorem head_bounds {ctx : Ctx} {n N : Nat} {x : MSt} (i : Inv ctx n x) (le : n ≤ N) :
    InBounds ctx.SB (ctx.SB + 3*N) (OUT + ctx.tot.length) x := by
  have := cursors i
  unfold InBounds
  omega

private theorem pop_bounds {ctx : Ctx} {n N : Nat} {x : MSt} (i : Inv ctx n x) (le : n ≤ N)
    (nz : x.regs 19 ≠ 0) :
    InBounds ctx.SB (ctx.SB + 3*N) (OUT + ctx.tot.length) (lrun pop x) := by
  have := cursors i
  obtain ⟨W,done,_,⟨_,sp,_⟩,_,_,live⟩ := i
  unfold InBounds
  lsimp
  omega

/-- Includes the internal scans, copies, and every intermediate push. A step
pops exactly one active item, then grows both cursors monotonically from the
post-pop state to the next loop head with strictly smaller work potential. -/
theorem loop_checked {ctx : Ctx} {n N : Nat} {x : MSt} (i : Inv ctx n x) (le : n ≤ N) :
    ∃ y, Checked (InBounds ctx.SB (ctx.SB + 3*N) (OUT + ctx.tot.length))
        (.whilenz 19 mainBody) x y ∧ At y.mem OUT ctx.tot ∧ y.regs 9 = OUT + ctx.tot.length := by
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    have begin := head_bounds i le
    by_cases stop : x.regs 19 = 0
    · refine ⟨x,.w_z stop begin,?_⟩
      obtain ⟨W,done,_,hg,_,eq,live⟩ := i
      cases W with
      | nil =>
        simp at eq
        rw [← eq]
        exact ⟨hg.2.2.2.2.2.1,hg.2.2.2.2.1⟩
      | cons => simp at live; omega
    obtain ⟨next,_,step,m,lt,j⟩ := main_step i stop
    have small : m ≤ N := by omega
    obtain ⟨y,tail,post⟩ := ih m lt j small
    refine ⟨y,.w_nz stop ?_ tail,post⟩
    cases step with
    | seq down up =>
      obtain ⟨_,popEval⟩ := lrun_runs pop rfl x
      have after := pop_bounds i le stop
      rw [← (down.det popEval).1] at after
      exact .seq ((ramp down false rfl).2 _ _ _ begin after)
        ((ramp up true rfl).2 _ _ _ after (head_bounds j small))


def workBounds (s : Stmt) := InBounds (stackBase s) (stackEnd s) (OUT + (assemble (compile s)).length)

def seedBounds (s : Stmt) := InBounds (stackBase s) (stackEnd s) (stackBase s)

/-- The only suffix admitted here is the actual stack initialization and
work loop. The scratch copy cursor still equals SB during the initial push.
After that push r9 resets to OUT and stays in the output span. -/
inductive Build (s : Stmt) : Stmt → MSt → MSt → Prop where
  | start {x a b y z c d e f} : Eval (li 4 0) x a c → Eval (addI 10 9 4) a b d →
      Eval (addI 8 9 4) b y e → Checked (seedBounds s) (push 0 20 20) y z →
      ∀ {u v}, Eval (li 9 OUT ⨾ subI 19 8 10) z u f →
      Checked (workBounds s) (.whilenz 19 mainBody) u v →
      Build s ((li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10) ⨾
        .whilenz 19 mainBody) x v
  | seq {a b x y z c} : Eval a x y c → Build s b y z → Build s (.seq a b) x z

theorem Build.eval {s t x y} (h : Build s t x y) : ∃ c, Eval t x y c := by
  induction h with
  | start a b d p r l =>
    obtain ⟨_,e⟩ := p.eval
    obtain ⟨_,t⟩ := l.eval
    exact ⟨_,.seq (.seq a (.seq b (.seq d (.seq e r)))) t⟩
  | seq e _ ih => obtain ⟨_,r⟩ := ih; exact ⟨_,.seq e r⟩

private def verified (s t : Stmt) (st : MSt) : Prop :=
  ∃ y, Build s t st y ∧ At y.mem OUT (assemble (compile s)) ∧ y.regs 9 = OUT + (assemble (compile s)).length

private theorem before {s a b x} (h : Runs a x fun m => verified s b m) :
    verified s (.seq a b) x := by
  obtain ⟨_,_,e,y,r,q⟩ := h
  exact ⟨y,.seq e r,q⟩

private theorem finish {s : Stmt} {x : MSt} (m : Nat → Nat) (h9 : x.regs 9 = stackBase s)
    (h : Inv ⟨m,copyBase s,stackBase s,assemble (compile s)⟩ (sz s)
      (lrun (li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10) x)) :
    verified s ((li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10) ⨾
        .whilenz 19 mainBody) x := by
  obtain ⟨y,run,post⟩ := loop_checked h (Nat.le_refl _)
  let a := lrun (li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4) x
  obtain ⟨_,p⟩ := lrun_runs (push 0 20 20) rfl a
  obtain ⟨_,r⟩ := lrun_runs (li 9 OUT ⨾ subI 19 8 10) rfl (lrun (push 0 20 20) a)
  refine ⟨y,.start .basic .basic .basic ((ramp p true rfl).2 _ _ _ ?_ ?_) r run,post⟩
  all_goals
    have pos : 1 ≤ sz s := by cases s <;> simp [sz] <;> omega
    have lo : OUT ≤ stackBase s := by unfold stackBase copyBase; omega
    unfold InBounds stackEnd
    dsimp only [a]
    lsimp
    omega

private theorem seed_inv {s : Stmt} {x : MSt} (h9 : x.regs 9 = stackBase s)
    (e20 : x.regs 20 = copyBase s) (hat : At x.mem (copyBase s) (ser s)) :
    Inv ⟨x.mem,copyBase s,stackBase s,assemble (compile s)⟩ (sz s)
      (lrun (li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10) x) := by
  refine ⟨[.comp (copyBase s) s],[],by simp [wtW,Item.wt],
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,by simp [Item.out],?_⟩
  all_goals try dsimp only
  · lsimp; omega
  · lsimp; simp only [List.length_cons,List.length_nil]; omega
  · simp only [stk_cons,stk_nil,List.nil_append,Item.enc,At_cons,At_nil,and_true]
    lsimp; (repeat' split) <;> omega
  · intro a h1 h2; lsimp; (repeat' split) <;> omega
  · lsimp; rfl
  · simp [At]
  · rw [assemble_length]; unfold copyBase; omega
  · exact Nat.le_add_right _ _
  · exact Nat.zero_le _
  · intro a t mem
    simp only [List.mem_singleton,Item.comp.injEq] at mem
    obtain ⟨rfl,rfl⟩ := mem
    exact ⟨hat,Nat.le_refl _,Nat.le_refl _⟩
  · lsimp; simp only [List.length_cons,List.length_nil]; omega

/-- The same serialized input precondition as stage1_spec, now with a checked
execution and both cursor limits from the initial push through loop exit. -/
theorem stage1_checked (s : Stmt) (st : MSt) (hin : At st.mem IN (ser s)) :
    ∃ y, Build s stage1 st y ∧ At y.mem OUT (assemble (compile s)) ∧
      y.regs 9 = OUT + (assemble (compile s)).length := by
  change verified s stage1 st
  apply before; apply Runs.lf rfl
  apply before; apply scan_spec s
  · lsimp; exact hin
  intro st1 h1 h2 hm1 _
  simp only [lrun,execB,li,upd_apply,↓reduceIte] at h1
  apply before; apply Runs.lf rfl
  apply before; apply copy_spec (ser s)
  · lsimp; rw [hm1]; exact hin
  · lsimp; omega
  · lsimp; omega
  intro st2 _ h9 hat hm2 hR2
  simp only [lrun,execB,li,addI,subI,upd_apply,Nat.reduceEqDiff,↓reduceIte] at h9 hat hm2
  have e20 := hR2 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [lrun,execB,li,addI,subI,upd_apply,Nat.reduceEqDiff,↓reduceIte] at e20
  rw [h1,h2] at e20 h9 hat hm2
  apply finish st2.mem (by unfold stackBase copyBase; omega)
  apply seed_inv
  · unfold stackBase copyBase; omega
  · unfold copyBase; omega
  · exact At_eq hat (by unfold copyBase; omega)

/-- Parsed, validated bytes imply a finite layout and a checked execution
with the same final state as fetched stage1. The stack bound applies to
every intermediate r8 value while the stack is live, including the first
push. The separate code-fetch memory is the one from `source_to_binary`.
This does not assert an RV64 hardware simulation. -/
theorem production {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hw : Validated.WordsFit cs) (hlen : cs.length ≤ maxText)
    (st : MSt) (hin : At st.mem IN (ser s)) (base : Nat) :
    Layout cs s ∧ (∀ w ∈ ser s, w < 2^64) ∧ (∀ w ∈ assemble (compile s), w < 2^64) ∧
    ∃ y cost, Build s stage1 st y ∧
      StepsF (fetchW (loadImg st.mem base (assemble (compile stage1))) base (compile stage1).length)
        0 st (compile stage1).length y cost ∧ At y.mem OUT (assemble (compile s)) ∧
      y.regs 9 = OUT + (assemble (compile s)).length ∧ y.regs 9 ≤ OUT + 4*cs.length := by
  have bounds := layout hp hlen
  obtain ⟨y,run,output,cursor⟩ := stage1_checked s st hin
  obtain ⟨cost,ev⟩ := run.eval
  refine ⟨bounds,serialized_words hp hw,image_words hp hw hlen,y,cost,run,
    source_to_binary ev base,output,cursor,?_⟩
  rw [cursor]
  exact Nat.add_le_add_left bounds.publication OUT

end FormLang.Stage2.Resource
