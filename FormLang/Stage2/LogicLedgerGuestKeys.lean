import FormLang.Stage2.LogicLedgerGuestScan
import FormLang.Stage2.LogicFormulaGuestFrame

/-!
# Slot 12: private ledger keys

A suffix is interned before its predecessor. The induction hypothesis ends
at `pair_done`, where `p` still addresses the first name of that suffix and
`node` is its key. No assumption is made about which calls allocate.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb.Ledger
open LogicSource (Bytes)
open Radix Tactics

/-- Between calls only `p`, the arguments and the return code change. -/
structure Setup (s t : St) : Prop where
  n : t.regs R.n = s.regs R.n
  out : t.regs R.out = s.regs R.out
  indices : t.regs R.indices = s.regs R.indices
  heap : t.regs R.heap = s.regs R.heap
  mode : t.regs R.mode = s.regs R.mode
  variableId : t.regs R.variableId = s.regs R.variableId
  start : t.regs R.start = s.regs R.start
  tok : t.regs R.tok = s.regs R.tok
  stack : t.regs R.stack = s.regs R.stack
  binder : t.regs R.binder = s.regs R.binder
  mem : t.mem = s.mem

/-- The backwards walk and the formula constructors leave the stack,
found bit, cursor, first name and every binder record in place. -/
structure Segment (addr : Names) (p : Cursor) (s : St) (f : Table)
    (q : Cursor) (t : St) (g : Table) : Prop extends Frame s t f g where
  run : Run p s q t
  ready : Ready addr t g
  start : t.regs R.start = s.regs R.start
  tok : t.regs R.tok = s.regs R.tok
  stack : t.regs R.stack = s.regs R.stack
  binder : t.regs R.binder = s.regs R.binder
  saved : ∀ i, 5004 ≤ i → i ≤ 6259 → t.mem i = s.mem i
  binders : ∀ a b, g a (8*b + 3) = f a (8*b + 3)

variable {addr : Names} {s t u : St} {f g h : Table} {p q r : Cursor}
  {i j : Nat} {w : Bytes} {ws : List Bytes}

theorem Segment.setup (ready : Ready addr s f) (run : Run p s q t) (pre : Setup s t) :
    Segment addr p s f q t f :=
  ⟨.same pre.mode pre.variableId pre.indices pre.mem, run,
    ready.frame pre.n pre.indices pre.out pre.heap (fun i _ => congrFun pre.mem i),
    pre.start, pre.tok, pre.stack, pre.binder, fun i _ _ => congrFun pre.mem i, fun _ _ => rfl⟩

theorem Segment.trans (st : Segment addr p s f q t g) (tu : Segment addr q t g r u h) :
    Segment addr p s f r u h :=
  ⟨st.toFrame.trans tu.toFrame, st.run.trans tu.run, tu.ready,
    tu.start.trans st.start, tu.tok.trans st.tok, tu.stack.trans st.stack, tu.binder.trans st.binder,
    fun i lo hi => (tu.saved i lo hi).trans (st.saved i lo hi),
    fun a b => (tu.binders a b).trans (st.binders a b)⟩

theorem Segment.call (pre : Segment addr p s f B.intern t g) (C : Context addr)
    (root : Root addr t (t.regs R.a)) (tag : t.regs R.tag ≤ 5) (other : t.regs R.tag ≠ 3)
    (bound : t.regs R.b < 1943216) {code : Nat} (ret : t.regs R.ret = code)
    (pass : ¬Rejected p s) :
    ∃ u h, Segment addr p s f (resume code) u h ∧ u.regs R.p = t.regs R.p ∧
      Hit h (t.regs R.tag) (t.regs R.a) (t.regs R.b) (u.regs R.node) := by
  obtain ⟨u, h, path, ready, out⟩ := C.call pre.ready root tag bound ret (noReject pass pre.run)
  refine ⟨u, h, pre.trans ?_, out.regs _ (by decide), returned_hit out⟩
  exact ⟨returned_frame pre.ready out, path, ready, out.regs _ (by decide),
    out.regs _ (by decide), out.regs _ (by decide), out.regs _ (by decide),
    returned_saved out, returned_other out tag other⟩

theorem Span.bounds {m : RAM} (span : Span addr m i j ws) : 2600000 ≤ i ∧ i ≤ j - 1 := by
  induction span with
  | last head => exact ⟨head.lo, Nat.le_refl _⟩
  | more head _ ih => exact ⟨head.lo, by omega⟩

theorem Span.head {m : RAM} (span : Span addr m i j (w :: ws)) : Cell addr m i w := by
  cases span with
  | last hd | more hd => exact hd

private abbrev pairArgs (s : St) :=
  setReg (setReg (setReg s R.tag 5) R.a (s.mem (s.regs R.p))) R.ret 2

private theorem pair (C : Context addr) (ready : Ready addr s f)
    (head : Cell addr s.mem (s.regs R.p) w) (suffix : Key addr f ws (s.regs R.b))
    (pass : ¬Rejected B.list_pair s) :
    ∃ t g, Segment addr B.list_pair s f B.pair_done t g ∧ t.regs R.p = s.regs R.p ∧
      Key addr g (w :: ws) (t.regs R.node) := by
  have pre : Segment addr B.list_pair s f B.intern (pairArgs s) f :=
    .setup ready (.assign (.assign (.assign (.jump .refl)))) (by constructor <;> rfl)
  have root : Root addr (pairArgs s) (s.mem (s.regs R.p)) := head.read.symm ▸ .name head.live
  have bound : s.regs R.b < 1943216 := by
    generalize s.regs R.b = b at suffix ⊢
    cases suffix with
    | nil => decide
    | cons _ _ hit => exact hit.bound ready.inv
  obtain ⟨t, g, run, pos, hit⟩ := pre.call C root (Nat.le_refl 5) (by change 5 ≠ 3; decide)
    bound (code := 2) rfl pass
  change Hit g 5 (s.mem (s.regs R.p)) (s.regs R.b) (t.regs R.node) at hit
  rw [head.read] at hit
  exact ⟨t, g, run, pos, .cons head.live (suffix.grow run.grow) hit⟩

private abbrev back (s : St) :=
  setReg (setReg s R.p (s.regs R.p - 2)) R.b (s.regs R.node)

private theorem again (ready : Ready addr s f) (more : s.regs R.start ≤ s.regs R.p - 2) :
    Segment addr B.pair_done s f B.list_pair (back s) f :=
  .setup ready (.assign (.assign (.yes (decide_eq_true more) .refl))) (by constructor <;> rfl)

/-- Execute the actual stride-two backwards walk, starting at the last name
with the private nil sentinel. `start` can precede this range while the
induction is visiting a proper suffix. -/
theorem Span.walk (span : Span addr s.mem i j ws) (C : Context addr) (ready : Ready addr s f)
    (start : s.regs R.start ≤ i) (pos : s.regs R.p = j - 1) (zero : s.regs R.b = 0)
    (pass : ¬Rejected B.list_pair s) :
    ∃ t g, Segment addr B.list_pair s f B.pair_done t g ∧ t.regs R.p = i ∧
      Key addr g ws (t.regs R.node) := by
  induction span with
  | @last i w head =>
    have peq : s.regs R.p = i := pos
    obtain ⟨t, g, run, eq, key⟩ := pair C ready (w := w) (ws := [])
      (by rw [peq]; exact head) (by rw [zero]; exact .nil) pass
    exact ⟨t, g, run, eq.trans peq, key⟩
  | @more i j w ws head _ ih =>
    obtain ⟨t, g, rest, pAt, tail⟩ := ih (by omega) pos
    have step := rest.trans (again rest.ready (by rw [rest.start, pAt]; exact start))
    have loc : (back t).regs R.p = i := by change t.regs R.p - 2 = i; rw [pAt]; rfl
    have cur : Cell addr (back t).mem ((back t).regs R.p) w := by
      rw [loc]
      exact ⟨head.lo, head.hi, (step.tokens _ head.lo head.hi).trans head.read, head.live⟩
    obtain ⟨u, h, last, eq, key⟩ := pair C step.ready cur tail (noReject pass step.run)
    exact ⟨u, h, step.trans last, eq.trans loc, key⟩

abbrev request (s : St) (tag a b code : Nat) :=
  setReg (setReg (setReg (setReg s R.tag tag) R.a a) R.b b) R.ret code

private theorem key_root {node : Nat} (key : Key addr f (w :: ws) node) (inv : Inv addr s f) :
    Root addr s node := by
  cases key with
  | cons _ _ hit => exact hit.root inv

private theorem finish (C : Context addr) (ready : Ready addr s f)
    (last : s.regs R.p - 2 < s.regs R.start) (key : Key addr f (w :: ws) (s.regs R.node))
    (pass : ¬Rejected B.pair_done s) :
    ∃ t g, Segment addr B.pair_done s f B.ledger_done t g ∧
      Base addr g (w :: ws) (t.regs R.node) := by
  have pre : Segment addr B.pair_done s f B.intern (request (back s) 0 (s.regs R.node) 0 4) f :=
    .setup ready (.assign (.assign (.no (decide_eq_false (Nat.not_le.mpr last))
      (.assign (.assign (.assign (.assign (.jump .refl)))))))) (by constructor <;> rfl)
  obtain ⟨t, g, run, _, hit⟩ := pre.call C (key_root key pre.ready.inv)
    (Nat.zero_le 5) (by change 0 ≠ 3; decide) (by change 0 < 1943216; decide) (code := 4) rfl pass
  exact ⟨t, g, run, .list (key.grow run.grow) hit⟩

/-- A nonempty selected span always visits `list_pair`. The final
decrement exits through return code 4, not through the unit case. -/
theorem Span.atom (span : Span addr s.mem (s.regs R.start) j (w :: ws))
    (C : Context addr) (ready : Ready addr s f) (pos : s.regs R.p = j - 1)
    (pass : ¬Rejected B.list_start s) :
    ∃ t g, Segment addr B.list_start s f B.ledger_done t g ∧
      Base addr g (w :: ws) (t.regs R.node) := by
  have ge : s.regs R.start ≤ s.regs R.p := by rw [pos]; exact span.bounds.2
  have pre : Segment addr B.list_start s f B.list_pair (setReg s R.b 0) f :=
    .setup ready (.no (decide_eq_false (Nat.not_lt.mpr ge)) (.assign (.label .refl)))
      (by constructor <;> rfl)
  obtain ⟨t, g, pairs, atStart, key⟩ := span.walk (s := setReg s R.b 0) C pre.ready
    (Nat.le_refl _) pos rfl (noReject pass pre.run)
  have step := pre.trans pairs
  have last : t.regs R.p - 2 < t.regs R.start := by
    rw [atStart, step.start]; have := span.bounds.1; omega
  obtain ⟨u, h, atom, base⟩ := finish C step.ready last key (noReject pass step.run)
  exact ⟨u, h, step.trans atom, base⟩

end FormLang.Stage2.LogicParserGuest.Climb.Ledger
