import FormLang.Stage2.ImportsGuestLineScan

/-! From `next_line` to either another `next_line` or `keyword`. Hash
comments leave the span frozen. CR and LF advance one byte, NUL none. -/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

structure Source (s : St) (src : Cells) : Prop where
  bytes : Bytes src
  text : At s.mem (s.regs R.p) (src ++ [0])
  start : 2700000 ≤ s.regs R.p

structure Advance (s t : St) (src rest : Cells) : Prop extends Stable s t where
  source : Source t rest
  line : t.regs R.line = s.regs R.p
  mono : s.regs R.p ≤ t.regs R.p
  cursor : t.regs R.p + rest.length = s.regs R.p + src.length

structure Span (t : St) (row : Cells) : Prop where
  raw : At t.mem (t.regs R.line) row
  floor : 2700000 ≤ t.regs R.start
  start : t.regs R.line ≤ t.regs R.start
  stop : t.regs R.stop = t.regs R.start + (text row).length
  split : t.regs R.split = t.regs R.start + (key (text row)).length
  bound : t.regs R.stop ≤ t.regs R.p
  text : At t.mem (t.regs R.start) (text row)

variable {s t u : St} {src row rest xs : Cells} {c x y : Nat}

theorem Input.source (inp : Input s src) : Source s src := ⟨inp.bytes, inp.text, inp.start⟩

theorem Source.done (inp : Source s []) : Run B.next_line s B.done s :=
  Run.yes (l := .done) (decide_eq_true (At_cons.mp inp.text).1) Run.refl

namespace Scan

private structure Frozen (s t : St) (n : Nat) : Prop extends Move s t n where
  start : t.regs R.start = s.regs R.start
  stop : t.regs R.stop = s.regs R.stop
  edge : boundary t = boundary s

private theorem Frozen.trans (a : Frozen s t x) (b : Frozen t u y) : Frozen s u (x+y) :=
  ⟨a.toMove.trans b.toMove, b.start.trans a.start, b.stop.trans a.stop, b.edge.trans a.edge⟩

private theorem increment (s : St) (c : Nat) : Frozen s (inc s c) 1 :=
  ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem comment_load (read : s.mem (s.regs R.p) = c) :
    Run B.comment s (B.comment.drop 1) (setReg s R.ch c) := by
  subst c; exact Run.assign Run.refl

private def InRow (c : Nat) : Prop := c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13

private theorem skip_comment (data : At s.mem (s.regs R.p) xs) (ok : ∀ c ∈ xs, InRow c) :
    ∃ t, Run B.comment s B.comment t ∧ Frozen s t xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨s, Run.refl, ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨⟨nz, lf, cr⟩, bs⟩ := List.forall_mem_cons.mp ok
    have path : Run B.comment s B.comment (inc s c) :=
      (comment_load hd).trans (Run.no (decide_eq_false nz) (Run.assign (Run.no
        (decide_eq_false lf) (Run.yes (l := .comment) (decide_eq_true cr) Run.refl))))
    obtain ⟨t, tail, m⟩ := ih (s := inc s c) tl bs
    rw [List.length_cons, Nat.add_comm]
    exact ⟨t, path.trans tail, (increment s c).trans m⟩

private theorem suffix (data : At s.mem (s.regs R.p) (comment row))
    (ok : ∀ c ∈ comment row, InRow c) :
    ∃ t pc, Run B.scan s pc t ∧ (pc = B.scan ∨ pc = B.comment) ∧ Frozen s t (comment row).length := by
  rcases comment_start row with none | ⟨cs, hash⟩
  · rw [none]
    exact ⟨s, B.scan, Run.refl, .inl rfl,
      ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  · rw [hash] at data ok ⊢
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨t, tail, m⟩ := skip_comment (s := inc s 35) tl (List.forall_mem_cons.mp ok).2
    rw [List.length_cons, Nat.add_comm]
    exact ⟨t, B.comment, (ordinary hd (by decide) (by decide) (by decide)).trans
      (Run.yes (l := .comment) rfl tail), .inr rfl, (increment s 35).trans m⟩

private def width (c : Nat) := if c = 0 then 0 else 1

private theorem delimiter {pc} (site : pc = B.scan ∨ pc = B.comment)
    (read : s.mem (s.regs R.p) = c) (br : c = 0 ∨ c = 10 ∨ c = 13) :
    ∃ t, Run pc s B.classify t ∧ Frozen s t (width c) := by
  rcases br with rfl | rfl | rfl
  · refine ⟨setReg s R.ch 0, ?_, ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    rcases site with rfl | rfl
    · exact (load read).trans (Run.yes (l := .classify) rfl Run.refl)
    · exact (comment_load read).trans (Run.yes (l := .classify) rfl Run.refl)
  · refine ⟨inc s 10, ?_, increment s 10⟩
    rcases site with rfl | rfl
    · exact (load read).trans (Run.no rfl (Run.assign (Run.yes (l := .classify) rfl Run.refl)))
    · exact (comment_load read).trans (Run.no rfl (Run.assign (Run.yes (l := .classify) rfl Run.refl)))
  · refine ⟨inc s 13, ?_, increment s 13⟩
    rcases site with rfl | rfl
    · exact (load read).trans (Run.no rfl (Run.assign (Run.no rfl
        (Run.yes (l := .classify) rfl Run.refl))))
    · exact (comment_load read).trans (Run.no rfl (Run.assign (Run.no rfl
        (Run.no rfl (Run.label Run.refl)))))

private theorem layout (inp : Source s src) (r : Row src row rest) :
    ∃ c, (c = 0 ∨ c = 10 ∨ c = 13) ∧ At s.mem (s.regs R.p) row ∧
      s.mem (s.regs R.p + row.length) = c ∧
      At s.mem (s.regs R.p + row.length + width c) (rest ++ [0]) ∧
      row.length + width c + rest.length = src.length := by
  have data := inp.text
  rcases r.tail with ⟨rfl, rfl⟩ | ⟨c, br, rfl⟩
  · obtain ⟨a, b⟩ := At_append.mp data
    exact ⟨0, .inl rfl, a, (At_cons.mp b).1, b, rfl⟩
  · rw [List.append_assoc, List.cons_append, At_append, At_cons] at data
    refine ⟨c, .inr br, data.1, data.2.1, ?_, ?_⟩
    · rw [width, ite_eq_right (show c ≠ 0 by omega)]; exact data.2.2
    · rw [width, ite_eq_right (show c ≠ 0 by omega), List.length_append, List.length_cons]; omega

private theorem begin_scan (inp : Source s src) (ne : src ≠ []) :
    ∃ t, Run B.next_line s B.scan t ∧ Stable s t ∧ t.regs R.line = s.regs R.p ∧
    t.regs R.p = s.regs R.p ∧ t.regs R.start = 0 ∧ boundary t = 0 := by
  have nz : s.mem (s.regs R.p) ≠ 0 := by
    cases src with
    | nil => contradiction
    | cons c cs =>
      rw [(At_cons.mp inp.text).1]
      exact Nat.ne_of_gt (inp.bytes c (.head _)).1
  let a := setReg (setReg s R.line (s.regs R.p)) R.start 0
  refine ⟨setReg (setReg a R.stop 0) R.split 0, ?_, ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl⟩
  exact Run.no (decide_eq_false nz) (Run.assign (Run.assign (Run.assign (Run.assign
    (Run.label Run.refl)))))

private theorem classify (nz : s.regs R.start ≠ 0) :
    ∃ t, Run B.classify s B.keyword t ∧ Move s t 0 ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.stop = s.regs R.stop ∧ t.regs R.split = boundary s := by
  unfold boundary
  split
  · rename_i z
    refine ⟨setReg s R.split (s.regs R.stop), ?_, ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,
      rfl,rfl,rfl⟩
    exact Run.no (decide_eq_false nz) (Run.no (decide_eq_false (not_not_intro z))
      (Run.assign (Run.label Run.refl)))
  · rename_i nonzero
    exact ⟨s, Run.no (decide_eq_false nz) (Run.yes (l := .keyword) (decide_eq_true nonzero)
      Run.refl), ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl,rfl,rfl⟩

private theorem shape (r : Row src row rest) (ok : Bytes src) :
    (∀ c ∈ clean row, Plain c) ∧ (∀ c ∈ comment row, InRow c) := by
  have interior (c) (hc : c ∈ row) : InRow c :=
    ⟨Nat.ne_of_gt ((r.bytes ok).1 c hc).1, r.unbroken c hc⟩
  have all : ∀ c ∈ clean row ++ comment row, InRow c := by rwa [clean_split]
  obtain ⟨pre, post⟩ := List.forall_mem_append.mp all
  refine ⟨?_, post⟩
  intro c hc
  obtain ⟨nz, lf, cr⟩ := pre c hc
  have no : (c != 35) = true := List.all_eq_true.mp List.all_takeWhile c hc
  exact ⟨nz, lf, cr, by simpa using no⟩

private theorem row_end (data : At s.mem (s.regs R.p) row)
    (pre : ∀ c ∈ clean row, Plain c) (post : ∀ c ∈ comment row, InRow c)
    (read : s.mem (s.regs R.p + row.length) = c) (br : c = 0 ∨ c = 10 ∨ c = 13)
    (pos : 0 < s.regs R.p) (fresh : s.regs R.start = 0) (zero : boundary s = 0) :
    ∃ t, Run B.scan s B.classify t ∧ Move s t (row.length + width c) ∧
      (text row = [] → t.regs R.start = 0) ∧
      (text row ≠ [] → t.regs R.start = s.regs R.p + (leading row).length ∧
        t.regs R.stop = t.regs R.start + (text row).length ∧
        boundary t = t.regs R.start + (key (text row)).length) := by
  have len : (clean row).length + (comment row).length = row.length := by
    rw [← List.length_append, clean_split]
  rw [← clean_split row, At_append] at data
  obtain ⟨t, head, m, blank, span⟩ := body data.1 pre pos fresh zero
  obtain ⟨u, pc, mid, site, n⟩ := suffix (s := t) (by rw [m.mem, m.p]; exact data.2) post
  have p : u.regs R.p = s.regs R.p + row.length := by rw [n.p, m.p, Nat.add_assoc, len]
  obtain ⟨v, tail, o⟩ := delimiter (s := u) site (by rwa [n.mem, m.mem, p]) br
  have frozen := n.trans o
  refine ⟨v, head.trans (mid.trans tail), ?_, fun emp => frozen.start.trans (blank emp), ?_⟩
  · rw [← len, Nat.add_assoc]; exact m.trans frozen.toMove
  · intro ne
    rw [frozen.start, frozen.stop, frozen.edge]
    exact span ne

end Scan

open Scan

private theorem checked_span {ptr : Nat} (raw : At t.mem ptr row) (lo : 2700000 ≤ ptr)
    (ln : t.regs R.line = ptr) (left : t.regs R.start = ptr + (leading row).length)
    (right : t.regs R.stop = t.regs R.start + (text row).length)
    (edge : t.regs R.split = t.regs R.start + (key (text row)).length)
    (progress : ptr + row.length ≤ t.regs R.p) : Span t row := by
  have bound : (leading row).length + (text row).length ≤ row.length := by
    have eq := congrArg List.length (clean_split row)
    rw [← trim_split row, List.length_append, List.length_append, List.length_append] at eq
    omega
  refine ⟨by rwa [ln], by omega, by omega, right, edge, by omega, ?_⟩
  rw [← clean_split row, ← trim_split row, At_append, At_append, At_append] at raw
  rw [left]; exact raw.1.2.1

/-- Exact source progress and span handed to the keyword recognizer. -/
theorem scan (inp : Source s src) (ne : src ≠ []) (r : Row src row rest) :
    ∃ t, Run B.next_line s (if text row = [] then B.next_line else B.keyword) t ∧
      Advance s t src rest ∧ (text row ≠ [] → Span t row) := by
  obtain ⟨c, br, raw, ch, suffix, len⟩ := layout inp r
  obtain ⟨a, init, same, line, p, fresh, zero⟩ := begin_scan inp ne
  obtain ⟨pre, post⟩ := shape r inp.bytes
  have lo := inp.start
  obtain ⟨b, path, m, blank, span⟩ := row_end (s := a) (by rwa [same.mem, p]) pre post
    (by rwa [same.mem, p]) br (by omega) fresh zero
  have st := same.trans m.toStable
  have pc : b.regs R.p = s.regs R.p + row.length + width c := by
    rw [m.p, p, Nat.add_assoc]
  have adv : Advance s b src rest :=
    ⟨st, ⟨(r.bytes inp.bytes).2, by rwa [st.mem, pc], by omega⟩, m.line.trans line,
      by omega, by omega⟩
  split
  · rename_i emp
    exact ⟨b, init.trans (path.trans (Run.yes (l := .next_line) (decide_eq_true (blank emp))
      Run.refl)), adv, fun nonempty => (nonempty emp).elim⟩
  · rename_i nonempty
    obtain ⟨start, stop, edge⟩ := span nonempty
    rw [p] at start
    obtain ⟨t, finish, n, left, right, split⟩ := classify (s := b) (by omega)
    have mem := n.mem.trans st.mem
    have ln := n.line.trans adv.line
    have cur : t.regs R.p = b.regs R.p := n.p
    refine ⟨t, init.trans (path.trans finish),
      ⟨st.trans n.toStable, ⟨adv.source.bytes, by rwa [mem, cur, pc], by rw [cur]; exact adv.source.start⟩,
        ln, by rw [cur]; exact adv.mono, by rw [cur]; exact adv.cursor⟩, fun _ => ?_⟩
    exact checked_span (by rw [mem]; exact raw) lo ln (left.trans start)
      (by rw [right, stop, left]) (by rw [split, edge, left])
      (by rw [cur, pc]; exact Nat.le_add_right _ _)

end FormLang.Stage2.ImportsGuest.Line
