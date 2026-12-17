import FormLang.Stage2.RegisterGuestStatement
import FormLang.Stage2.RegisterGuestPassFirst

/-!
# First-pass frame for a mixed program

The code segment and record stream grow forward. At the previous LF the
unvisited tape and its stop word are intact. A reference is interned as
soon as it is emitted, even when its label is missing. Only definitions
write the label field. Thus we can track a partial table independently of
whether or not the later linker will succeed.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}
variable {rs : List MarkedRow} {n m entry : Nat} {r : Stmt n m} {rows : List Wire.Row}
  {ws : List Nat} {tab : NamedControl.Table} {names : List Bytes}

structure Frame (d : Dict) (ns vs : Names) (rs : List MarkedRow) (s : St)
    (entry : Nat) (rows : List Wire.Row) (ws : List Nat) : Prop where
  sym : Symbols d ns vs s.mem
  keys : Keys d s.mem
  count : s.regs R.count = ns.length
  lo : 1500012 ≤ s.regs R.p
  tape : Tape d s.mem (s.regs R.p) (lf :: lines rs)
  stop : s.mem (pos s + 3 * (lines rs).length) = 0
  end_lt : pos s + 3 * (lines rs).length < 2000000
  pc : s.regs R.pc = ptr rows.length
  gap : s.regs R.gap = ptr entry
  cursor : s.regs R.cursor = 1048576 + ws.length
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  code : At s.mem 10000 (Wire.words d rows)
  records : At s.mem 1048576 ws
  known : ∀ x, .ref x ∈ rows → d x ≠ 0

theorem begin_frame (a : ReadyBody d ns vs rs s) :
    Frame d ns vs rs s (Pass.slots vs) (Wire.fences (Pass.slots vs)) (Pass.vinit vs) := by
  refine ⟨a.symbols,a.keys,a.count,a.lower,a.tape,?_,?_,?_,a.gap.trans a.pc,a.cursor,
    a.split,a.total,?_,a.records,?_⟩
  · rw [show pos s + 3 * (lines rs).length = s.regs R.p + 3 * (lf :: lines rs).length by
      rw [List.length_cons]; unfold pos; omega]; exact a.stop
  · have := a.room; rw [List.length_cons] at this; unfold pos; omega
  · rw [Wire.length_fences]; exact a.pc
  · rw [Wire.words_fences]; exact a.code
  · simp [Wire.fences]

theorem Frame.input (f : Frame d ns vs (ts :: rs) s entry rows ws) (bound : ws.length ≤ 65536) :
    Input d ns vs ts s := by
  have := f.lo
  have p := f.pc
  unfold ptr at p
  have c := f.cursor
  refine ⟨f.sym,f.keys,f.tape.1.code,?_,f.count,by unfold pos; omega,by omega,by omega,by omega⟩
  have tape := f.tape.2
  rw [lines,List.flatMap_cons] at tape
  exact (Tape.append_iff.mp tape).1

private theorem regs (s : St) (d : Dict) (b : Option Bytes) : (marked s d b).regs = (start s).regs := by
  cases b <;> rfl

namespace Step
variable (h : Step d r ts s t)
include h

theorem p : t.regs R.p = pos s + 3 * ts.length := by
  have := h.emitted.p; rw [regs] at this; exact this

theorem pc : t.regs R.pc = s.regs R.pc + 4 * r.width := by
  have := h.emitted.pc; rw [regs,Wire.length_words,Wire.length_stmt] at this; exact this

theorem cursor : t.regs R.cursor = s.regs R.cursor + r.record.length := by
  have := h.emitted.cursor; rw [regs] at this; exact this

theorem count : t.regs R.count = s.regs R.count := by
  have := h.emitted.count; rw [regs] at this; exact this

theorem gap : t.regs R.gap = s.regs R.gap := by
  have := h.emitted.gap; rw [regs] at this; exact this

theorem words : At t.mem (s.regs R.pc) (Wire.words d (Wire.stmt r)) := by
  have := h.emitted.rows; rw [regs] at this; exact this

theorem records : At t.mem (s.regs R.cursor) r.record := by
  have := h.emitted.records; rw [regs] at this; exact this



theorem same (sym : Symbols d ns vs s.mem) {i : Nat} (hi : i < 2000000)
    (stack : 5248 ≤ i) (code : i < s.regs R.pc ∨ t.regs R.pc ≤ i)
    (region : i < s.regs R.cursor ∨ t.regs R.cursor ≤ i) : t.mem i = s.mem i := by
  have saved := h.emitted.same i (.inr stack)
  rw [regs] at saved
  refine (saved code region).trans ?_
  cases b : r.binds with
  | none => rfl
  | some x =>
    have := sym.bounds x (h.binder x b)
    exact ite_eq_right (show i ≠ d x + 4 by omega)

variable (sym : Symbols d ns vs s.mem) (pcs : t.regs R.pc ≤ 1500000)
    (endRec : t.regs R.cursor ≤ 1500000)
include sym pcs endRec

theorem symbols : Symbols d ns vs t.mem := by
  apply h.emitted.scalar pcs endRec
  cases b : r.binds with
  | none => exact sym
  | some x => exact sym.label (h.binder x b) _

theorem label (x : Bytes) (known : d x ≠ 0) :
    t.mem (d x + 4) = if r.binds = some x then s.regs R.pc else s.mem (d x + 4) := by
  have := sym.bounds x known
  rw [h.emitted.above pcs endRec _ (by omega)]
  cases b : r.binds with
  | none => rfl
  | some y =>
    change (if d x + 4 = d y + 4 then _ else _) = _
    simp only [Nat.add_right_cancel_iff,sym.name_eq known,Option.some.injEq,eq_comm (a := x)]
    rfl

theorem tape (i : Nat) (lo : 1500000 ≤ i) (hi : i < 2000000) : t.mem i = s.mem i :=
  h.same sym hi (by omega) (.inr (by omega)) (.inr (by omega))

end Step

private theorem advance_tape (f : Frame d ns vs (ts :: rs) s entry rows ws)
    (h : Step d r ts s t) (same : ∀ i, 1500000 ≤ i → i < 2000000 → t.mem i = s.mem i) :
    Tape d t.mem (t.regs R.p) (lf :: lines rs) ∧ t.mem (pos t + 3 * (lines rs).length) = 0 ∧
    pos t + 3 * (lines rs).length < 2000000 := by
  have lo := f.lo
  have p := h.p
  have tape := f.tape.2
  have endLt := f.end_lt
  have stop := f.stop
  rw [Pass.lines_cons] at tape
  rw [Pass.lines_cons,List.length_append,List.length_cons] at endLt stop
  have eq : pos t + 3 * (lines rs).length = pos s + 3 * (ts.length + ((lines rs).length + 1)) := by
    unfold pos at *; omega
  rw [eq,h.p]
  refine ⟨(Tape.append_iff.mp tape).2.frame ?_,(same _ ?_ endLt).trans stop,endLt⟩
  · intro i a b; rw [List.length_cons] at b
    unfold pos at *; exact same _ (by omega) (by omega)
  · unfold pos; omega


private theorem extend_code (f : Frame d ns vs (ts :: rs) s entry rows ws)
    (h : Step d r ts s t) (room : t.regs R.pc < 75536) (space : t.regs R.cursor ≤ 1500000) :
    At t.mem 10000 (Wire.words d (rows ++ Wire.stmt r)) ∧
    At t.mem 1048576 (ws ++ r.record) := by
  have pc := f.pc
  have cursor := f.cursor
  unfold ptr at pc
  rw [Wire.words_append,At_append,At_append]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    refine (h.same f.sym ?_ (by omega) (.inl ?_) (.inl ?_)).trans (f.code i hi)
    all_goals rw [Wire.length_words] at hi; have := h.pc; omega
  · rw [Wire.length_words,← pc]; exact h.words
  · intro i hi
    have cursorBound : s.regs R.cursor < 2000000 := by
      have := h.cursor
      omega
    exact (h.same f.sym (by omega) (by omega) (.inr (by omega)) (.inl (by omega))).trans (f.records i hi)
  · rw [← cursor]; exact h.records

theorem Frame.advance (f : Frame d ns vs (ts :: rs) s entry rows ws) (h : Step d r ts s t)
    (room : t.regs R.pc < 75536) (space : t.regs R.cursor ≤ 1500000) :
    Frame d ns vs rs t entry (rows ++ Wire.stmt r) (ws ++ r.record) := by
  have stable := h.tape f.sym (by omega) space
  obtain ⟨tape,stop,hi⟩ := advance_tape f h stable
  obtain ⟨code,records⟩ := extend_code f h room space
  have lo := f.lo
  have cursor := f.cursor
  refine ⟨h.symbols f.sym (by omega) space,f.keys.transport (.refl _) (fun i a b => stable i a (by omega)),
    h.count.trans f.count,?_,tape,stop,hi,?_,h.gap.trans f.gap,?_,?_,?_,code,records,?_⟩
  · rw [h.p]; unfold pos; omega
  · rw [h.pc,f.pc,List.length_append,Wire.length_stmt]; unfold ptr; omega
  · rw [h.cursor,cursor,List.length_append]; omega
  · exact (h.same f.sym (by decide) (by decide) (.inr (by omega)) (.inl (by omega))).trans f.split
  · exact (h.same f.sym (by decide) (by decide) (.inr (by omega)) (.inl (by omega))).trans f.total
  · intro x hit
    rcases List.mem_append.mp hit with old | new
    · exact f.known x old
    · exact h.reference x ((Wire.ref_stmt _ _).mp new)

end FormLang.Stage2.RegisterGuest.Body
