import FormLang.Stage2.TermParserGuestGrammarInput

/-!
Frame rules for the concrete continuation stack, scope slots, output
cursor, token tape, global-ID cells and snapshots. The action prefix is
recorded in forward order, in the same units as `TermSource.Emits`.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost SelfHost.Stage1

def number (g : Globals) (name : Bytes) := ((g.idxOf? name).map Nat.succ).getD 0

theorem number_zero {g : Globals} {name : Bytes} : number g name = 0 ↔ name ∉ g := by
  rw [← List.idxOf?_eq_none_iff]
  unfold number
  cases g.idxOf? name <;> simp

structure Session (e : Env) (g : Globals) (ws : Bytes) (s : St) : Prop where
  dirty : s.mem 524286 ≠ 0
  budget : s.regs R.budget = e.mode.limit
  globals : s.regs R.globals = g.length
  table : ∀ {name}, e.tab.valid name → s.mem (e.tab.addr name+3) = number g name
  copied : ∀ i, e.quotes i → Copied s.mem e.snap i
  n : ws.length = 2 * s.regs R.n
  out : s.regs R.out = 1048577 + ws.length
  data : At s.mem 1048577 ws

structure Inv (c : Context) (ks : Stack) (l : Scope) (ws : Bytes) (ts : Tape) (s : St) : Prop
    extends Session c.e c.g ws s where
  decl : s.regs R.decl = c.decl
  name : s.regs R.name = c.name
  stack : s.regs R.stack = sp ks
  scope : s.regs R.scope = top l
  depth : sp ks ≤ 10520
  height : top l ≤ 20130
  saved : Saved s.mem ks
  locals : Locals c.e.tab s.mem l
  input : Input c ts s.mem (s.regs R.tok)

/-- Scratch registers (including `app`, `peak` and `tmp`) are handled by
individual control points, not the persistent memory invariant. -/
structure Stable (s t : St) : Prop where
  budget : t.regs R.budget = s.regs R.budget
  globals : t.regs R.globals = s.regs R.globals
  decl : t.regs R.decl = s.regs R.decl
  name : t.regs R.name = s.regs R.name
  stack : t.regs R.stack = s.regs R.stack
  scope : t.regs R.scope = s.regs R.scope

structure Same (s t : St) : Prop extends Stable s t where
  mem : t.mem = s.mem
  tok : t.regs R.tok = s.regs R.tok
  n : t.regs R.n = s.regs R.n
  out : t.regs R.out = s.regs R.out

def Protected (ks : Stack) (l : Scope) (i : Nat) :=
  (4997 ≤ i ∧ i ≤ 4999) ∨ (10000 ≤ i ∧ i < sp ks) ∨ (20000 ≤ i ∧ i < top l) ∨
  i = 524286 ∨ 2300000 ≤ i

variable {c : Context} {ks : Stack} {l : Scope} {ws xs : Bytes} {ts tail : Tape} {s t u : St}

theorem Inv.limit (h : Inv c ks l ws ts s) : s.regs R.budget ≤ 524288 := by
  rw [h.budget]; cases c.e.mode <;> decide

theorem Inv.update (h : Inv c ks l ws ts s) (stable : Stable s t)
    (keep : ∀ i, Protected ks l i → t.mem i = s.mem i)
    (tok : Input c tail s.mem (t.regs R.tok)) (n : xs.length = 2 * t.regs R.n)
    (out : t.regs R.out = 1048577 + xs.length) (data : At t.mem 1048577 xs) :
    Inv c ks l xs tail t := by
  refine ⟨⟨?_,stable.budget.trans h.budget,stable.globals.trans h.globals,?_,?_,n,out,data⟩,
    stable.decl.trans h.decl,stable.name.trans h.name,stable.stack.trans h.stack,
    stable.scope.trans h.scope,h.depth,h.height,?_,?_,?_⟩
  · rw [keep _ (by unfold Protected; omega)]; exact h.dirty
  · intro name live
    have bound := c.e.tab.bounds live
    exact (keep _ (by unfold Protected; omega)).trans (h.table live)
  · intro i hi
    exact (h.copied i hi).frame fun k hk => keep k (by unfold Protected; omega)
  · exact h.saved.frame fun i lo hi => keep i (.inr (.inl ⟨lo,hi⟩))
  · exact h.locals.frame fun i lo hi => keep i (.inr (.inr (.inl ⟨lo,hi⟩)))
  · exact tok.frame fun i lo _ => keep i (.inr (.inr (.inr (.inr lo))))

theorem Inv.same (h : Inv c ks l ws ts s) (eq : Same s t) : Inv c ks l ws ts t :=
  h.update eq.toStable (fun i _ => congrFun eq.mem i) (eq.tok.symm ▸ h.input)
    (eq.n.symm ▸ h.n) (eq.out.trans h.out) (eq.mem.symm ▸ h.data)

def advance (s : St) := setReg s R.tok (s.regs R.tok + 3)

theorem Inv.next {x : Token} (h : Inv c ks l ws (x :: ts) s) : Inv c ks l ws ts (advance s) := by
  cases x
  exact h.update (by constructor <;> rfl) (fun _ _ => rfl) h.input.next h.n h.out h.data

theorem Inv.poke (h : Inv c ks l ws ts s) {i : Nat} (v : Nat)
    (low : sp ks ≤ i) (high : i < 20000 ∨ top l ≤ i ∧ i < 21000) :
    Inv c ks l ws ts (store s i v) := by
  refine h.update (by constructor <;> rfl) ?_ h.input h.n h.out (At_upd_out h.data (by omega))
  intro j hj
  have base : 10000 ≤ sp ks := Nat.le_add_right _ _
  unfold Protected at hj
  exact ite_eq_right (by omega : j ≠ i)

theorem Inv.cell (h : Inv c ks l ws ts s) {i : Nat} (v : Nat) (offset : i ≤ 3) :
    Inv c ks l ws ts (store s (s.regs R.stack+i) v) := by
  have := h.stack
  have := h.depth
  exact h.poke v (by omega) (by omega)

def push (s : St) := setReg s R.stack (s.regs R.stack + 4)
def pop (s : St) := setReg s R.stack (s.regs R.stack - 4)

theorem Inv.push {k : Slot} (h : Inv c ks l ws ts s) (depth : sp ks ≤ 10516)
    (slot : SlotAt s.mem (s.regs R.stack) k) : Inv c (k :: ks) l ws ts (push s) := by
  rw [h.stack] at slot
  refine ⟨⟨h.dirty,h.budget,h.globals,h.table,h.copied,h.n,h.out,h.data⟩,h.decl,h.name,?_,
    h.scope,?_,h.height,⟨slot,h.saved⟩,h.locals,h.input⟩
  · rw [sp_cons]; exact congrArg (·+4) h.stack
  · rw [sp_cons]; omega

theorem Inv.pop {k : Slot} (h : Inv c (k :: ks) l ws ts s) :
    Inv c ks l ws ts (pop s) ∧ SlotAt s.mem ((pop s).regs R.stack) k := by
  obtain ⟨slot,rest⟩ := h.saved
  have depth := h.depth
  have ptr := h.stack
  rw [sp_cons] at depth ptr
  have stack : (Grammar.pop s).regs R.stack = sp ks := by change s.regs R.stack - 4 = _; omega
  exact ⟨⟨⟨h.dirty,h.budget,h.globals,h.table,h.copied,h.n,h.out,h.data⟩,h.decl,h.name,stack,
    h.scope,by omega,h.height,rest,h.locals,h.input⟩,stack.symm ▸ slot⟩

def enter (s : St) (v : Nat) := setReg (store s (s.regs R.scope) v) R.scope (s.regs R.scope + 1)
def leave (s : St) := setReg s R.scope (s.regs R.scope - 1)

theorem Inv.enter {x : Option Bytes} {v : Nat} (h : Inv c ks l ws ts s) (room : top l < 20130)
    (matchesName : ∀ n, c.e.tab.valid n → (v = c.e.tab.addr n ↔ x = some n)) :
    Inv c ks (x :: l) ws ts (enter s v) := by
  have scope := h.scope
  have depth := h.depth
  have low : 20000 ≤ top l := Nat.le_add_right _ _
  have ch := h.poke (i := s.regs R.scope) v (by omega) (by omega)
  refine ⟨⟨ch.dirty,ch.budget,ch.globals,ch.table,ch.copied,ch.n,ch.out,ch.data⟩,ch.decl,ch.name,
    ch.stack,congrArg (·+1) scope,depth,?_,ch.saved,⟨?_,ch.locals⟩,ch.input⟩
  · rw [top_cons]; omega
  · change ∀ n, _ → (Isa.upd s.mem (s.regs R.scope) v (top l) = _ ↔ _)
    rw [upd_apply,ite_eq_left scope.symm]
    exact matchesName

theorem Inv.leave {x : Option Bytes} (h : Inv c ks (x :: l) ws ts s) : Inv c ks l ws ts (leave s) := by
  have scope := h.scope
  have height := h.height
  rw [top_cons] at scope height
  refine ⟨⟨h.dirty,h.budget,h.globals,h.table,h.copied,h.n,h.out,h.data⟩,h.decl,h.name,h.stack,?_,
    h.depth,by omega,h.saved,h.locals.2,h.input⟩
  change s.regs R.scope - 1 = _; omega

def pair (s : St) (a b : Nat) :=
  let p := s.regs R.out
  let t := store (store s p a) (p+1) b
  setReg (setReg t R.out (p+2)) R.n (s.regs R.n + 1)

theorem Inv.pair (h : Inv c ks l ws ts s) (a b : Nat) (room : s.regs R.n ≤ 600000) :
    Inv c ks l (ws ++ [a,b]) ts (pair s a b) := by
  have lo := h.out
  have n := h.n
  have depth := h.depth
  have height := h.height
  refine h.update (by constructor <;> rfl) ?_ h.input ?_ ?_ ?_
  · intro i hi
    unfold Protected at hi
    change Isa.upd (Isa.upd s.mem _ a) _ b i = _
    rw [upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega)]
  · change (ws ++ [a,b]).length = 2 * (s.regs R.n + 1)
    rw [List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  · change s.regs R.out + 2 = _
    rw [List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  · change At (Isa.upd (Isa.upd s.mem (s.regs R.out) a) (s.regs R.out+1) b) 1048577 _
    rw [At_append,← h.out]
    refine ⟨At_upd_out (At_upd_out h.data (by omega)) (by omega),?_⟩
    simp [At_cons]

theorem Inv.reflect {i : Nat} {b : Bool} (h : Inv c ks l ws (⟨.reflect i,b⟩ :: ts) s)
    (reflect : Reflect) (ok : Success B.reflect s u) :
    ∃ t xs, Success B.after_atom t u ∧ Inv c ks l (ws ++ xs) ts t ∧ Reflected s t c.e.snap i xs := by
  have out := h.out
  have count := h.n
  obtain ⟨t,xs,done,r⟩ := reflect ok h.dirty h.limit (by omega) (i := i) h.input.arg
    (h.copied _ (h.input.quotes _ b (.head _)))
  have align := TermQuote.expand_aligned r.expanded
  have post := r.out
  have n := r.n
  have bound := r.bound
  have limit := h.limit
  have depth := h.depth
  have height := h.height
  refine ⟨t,xs,done,h.update ⟨r.budget,r.globals,r.decl,r.name,r.stack,r.scope⟩ ?_ ?_ ?_ ?_ ?_,r⟩
  · intro j hj
    unfold Protected at hj
    exact r.frame _ (by omega) (by omega) (by omega)
  · rw [r.tok]; exact h.input.next
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · rw [At_append,← h.out]
    exact ⟨At_frame h.data (fun j lo hi => r.frame _ (by omega) (by omega) (by omega)),r.data⟩

end FormLang.Stage2.TermParserGuest.Grammar
