import FormLang.Stage2.TermParserGuestGrammarReturn

/-!
Both an arrow and a named domain turn into a continuation of kind 5. This
module proves `open` and `body_done`, including the physical alias checks
needed because the guest loads saved fields *after* writing output pairs.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost.Stage1

variable {c : Context} {ks : Stack} {l : Scope} {ws : Bytes} {ts : Tape} {s u : St}
  {k : Bool} {x : Option Bytes} {v prev : Nat} {f e : Expr}

def Matches (tab : Table) (x : Option Bytes) (v : Nat) :=
  ∀ n, tab.valid n → (v = tab.addr n ↔ x = some n)

theorem anonymous_slot (a : Table) : Matches a none 0 := by
  intro n live
  have := a.bounds live
  simp only [reduceCtorEq,iff_false]; omega

theorem named_slot {a : Table} {name : Bytes} (live : a.valid name) (eq : v = a.addr name) :
    Matches a (some name) v := by
  intro n known
  rw [eq,Option.some.injEq]
  exact ⟨a.inj live known,congrArg _⟩

private theorem slot_frame {k : Slot} {mem mem' : Mem} {p : Nat} (slot : SlotAt mem p k)
    (keep : ∀ i, p ≤ i → i ≤ p + 3 → mem' i = mem i) : SlotAt mem' p k :=
  ⟨(keep _ (by omega) (by omega)).trans slot.kind, (keep _ (by omega) (by omega)).trans slot.peak,
    (keep _ (by omega) (by omega)).trans slot.arg, (keep _ (by omega) (by omega)).trans slot.op⟩

private theorem pair_preserves {slot : Slot} (h : Inv c ks l ws ts s)
    (live : SlotAt s.mem (s.regs R.stack) slot) (a b : Nat) :
    SlotAt (pair s a b).mem (s.regs R.stack) slot := by
  have := h.stack
  have := h.depth
  have := h.out
  apply slot_frame live
  intro i low high
  change Isa.upd (Isa.upd s.mem _ a) _ b i = _
  rw [upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega)]

private def opened (s : St) :=
  let p := s.regs R.stack
  let a := enter s (s.mem (p+2))
  let b := store (pair a 3 0) (p+1) (s.regs R.peak)
  push (setReg b R.tag (b.mem (p+3)))

/-- The exact state at `binder_separator`. Its input token has *not*
advanced yet. The extra stack test here matters for chained binders. -/
theorem openBinder (h : Inv c ks l ws ts s) (ok : Success B.openBinder s u)
    (slot : SlotAt s.mem (s.regs R.stack) ⟨5,prev,v,closeOp k⟩)
    (name : Matches c.e.tab x v) (peak : s.regs R.peak = f.depth)
    (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 257) :
    let next := (⟨5,f.depth,v,closeOp k⟩ : Slot) :: ks
    ∃ t, Inv c next (x :: l) (ws ++ [3,0]) ts t ∧ Success B.binder_separator t u ∧
      t.regs R.tag = closeOp k ∧ sp next ≤ 10516 ∧ t.regs R.n ≤ allowance c.e.mode next := by
  let p := s.regs R.stack
  let a := enter s (s.mem (p+2))
  let b := store (pair a 3 0) (p+1) (s.regs R.peak)
  have height : top l < 20130 := by unfold sp at depth; unfold top; omega
  have h₁ : Inv c ks (x :: l) ws ts a := h.enter height (slot.arg.symm ▸ name)
  have localSlot : SlotAt a.mem p ⟨5,prev,v,closeOp k⟩ := by
    apply slot_frame slot
    intro i low high
    have := h.scope
    have := h.stack
    have base : 20000 ≤ top l := Nat.le_add_right _ _
    exact ite_eq_right (by omega : i ≠ s.regs R.scope)
  have unchanged := pair_preserves h₁ localSlot 3 0
  have safe : a.regs R.n ≤ 600000 := allowance_safe (mode := c.e.mode) depth
    (show s.regs R.n ≤ allowance c.e.mode ks + 260 by omega)
  have h₂ : Inv c ks (x :: l) (ws ++ [3,0]) ts b :=
    (h₁.pair 3 0 safe).cell (i := 1) _ (by decide)
  have live : SlotAt b.mem p ⟨5,f.depth,v,closeOp k⟩ := by
    change SlotAt (Isa.upd (pair a 3 0).mem (p+1) (s.regs R.peak)) p _
    constructor <;> simp [upd_apply]
    · exact unchanged.kind
    · exact peak
    · exact unchanged.arg
    · exact unchanged.op
  have h₃ : Inv c (⟨5,f.depth,v,closeOp k⟩ :: ks) (x :: l) (ws ++ [3,0]) ts (opened s) :=
    (h₂.same (t := setReg b R.tag (b.mem (p+3))) (by constructor <;> constructor <;> rfl)).push depth live
  have enterOK : Success (.branch ⟨.reg R.stack,.gt,.lit 10516⟩ Label.deep.bytes :: B.binder_separator)
      (opened s) u := ok.after (.store (.assign (.store (.store (.assign (.assign (.store
        (.assign (.assign .refl)))))))))
  obtain ⟨bound,done⟩ := shallow enterOK
  refine ⟨opened s,h₃,done,live.op,?_,?_⟩
  · rw [← h₃.stack]; exact bound
  · change s.regs R.n + 1 ≤ allowance _ (_ :: _)
    rw [allowance_next]; omega

/-- The closing word is loaded from the saved slot. The returned peak
is `1 + max domain body`, independently of which operand is larger. -/
theorem closeBinder (h : Returned c (⟨5,f.depth,v,closeOp k⟩ :: ks) (x :: l) ws ts e s u) :
    ∃ t, Returned c ks l (ws ++ [closeOp k,0]) ts (.bind k x f e) t u := by
  obtain ⟨r,inv,returned,slot,_,peak,n⟩ := h.pop
  have start : Success B.body_done r u := returned
  let op := r.mem (r.regs R.stack+3)
  let t := pair (leave r) op 0
  have saved := pair_preserves inv.leave slot op 0
  have prev : t.mem (t.regs R.stack+1) = f.depth := saved.peak
  have limit := inv.limit
  have budget := inv.budget
  have post : Inv c ks l (ws ++ [closeOp k,0]) ts t := by
    have step : Inv c ks l (ws ++ [op,0]) ts t :=
      inv.leave.pair op 0 (show r.regs R.n ≤ 600000 by omega)
    have eq : op = closeOp k := slot.op
    rw [eq] at step
    exact step
  by_cases big : t.regs R.peak ≥ t.mem (t.regs R.stack+1)
  · let q := setReg t R.peak (t.regs R.peak+1)
    have ok : Success B.returned q u := start.after (.assign (.store (.store (.assign (.assign
      (.yes (decide_eq_true big) (.assign (.label .refl))))))))
    refine ⟨q,(post.same (by constructor <;> constructor <;> rfl)).returned ok ?_⟩
    change t.regs R.peak + 1 = max f.depth e.depth + 1
    change t.regs R.peak = e.depth at peak
    omega
  · let a := setReg t R.peak (t.mem (t.regs R.stack+1))
    let q := setReg a R.peak (a.regs R.peak+1)
    have ok : Success B.returned q u := start.after (.assign (.store (.store (.assign (.assign
      (.no (decide_eq_false big) (.assign (.label (.assign (.label .refl))))))))))
    refine ⟨q,(post.same (by constructor <;> constructor <;> rfl)).returned ok ?_⟩
    change t.mem (t.regs R.stack+1) + 1 = max f.depth e.depth + 1
    change t.regs R.peak = e.depth at peak
    omega

end FormLang.Stage2.TermParserGuest.Grammar
