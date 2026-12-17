import FormLang.Stage2.ImportsGuestLineParts

/-!
# Scanning the non-comment bytes of a resolver row

`boundary` is the effective end of the key: before the first space the
`split` register is still zero, so the current stop supplies it. The first
space freezes the boundary, even when later words contain more spaces.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

variable {s t u : St} {x y c : Nat} {xs row : Cells}

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.mode.trans a.mode, b.heap.trans a.heap, b.requests.trans a.requests,
   b.sp.trans a.sp, b.limit.trans a.limit⟩

structure Stable (s t : St) : Prop extends Frame s t where
  mem : t.mem = s.mem
  out : t.regs R.out = s.regs R.out
  pending : t.regs R.pending = s.regs R.pending

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨a.toFrame.trans b.toFrame, b.mem.trans a.mem, b.out.trans a.out, b.pending.trans a.pending⟩

namespace Scan

structure Move (s t : St) (n : Nat) : Prop extends Stable s t where
  line : t.regs R.line = s.regs R.line
  p : t.regs R.p = s.regs R.p + n

theorem Move.trans (a : Move s t x) (b : Move t u y) : Move s u (x + y) :=
  ⟨a.toStable.trans b.toStable, b.line.trans a.line, by rw [b.p, a.p, Nat.add_assoc]⟩

theorem Move.cons (a : Move s t 1) (b : Move t u xs.length) : Move s u (c :: xs).length := by
  rw [List.length_cons, Nat.add_comm]; exact a.trans b

def boundary (s : St) := if s.regs R.split = 0 then s.regs R.stop else s.regs R.split

def inc (s : St) (c : Nat) := setReg (setReg s R.ch c) R.p (s.regs R.p + 1)

def Plain (c : Nat) : Prop := c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 35

theorem load (read : s.mem (s.regs R.p) = c) :
    Run B.scan s (B.scan.drop 1) (setReg s R.ch c) := by
  subst c; exact Run.assign Run.refl

theorem ordinary (read : s.mem (s.regs R.p) = c) (nz : c ≠ 0) (lf : c ≠ 10) (cr : c ≠ 13) :
    Run B.scan s (B.scan.drop 5) (inc s c) :=
  (load read).trans (Run.no (decide_eq_false nz) (Run.assign (Run.no (decide_eq_false lf)
    (Run.no (decide_eq_false cr) Run.refl))))

private theorem space (read : s.mem (s.regs R.p) = c) (b : Plain c) (w : white c) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t 1 ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.stop = s.regs R.stop ∧ t.regs R.split = boundary s := by
  obtain ⟨nz, lf, cr, hash⟩ := b
  have route : Run B.scan s B.space (inc s c) := by
    refine (ordinary read nz lf cr).trans (Run.no (decide_eq_false hash) ?_)
    by_cases eq : c = 32
    · exact Run.yes (l := .space) (decide_eq_true eq) Run.refl
    have mid := (of_decide_eq_true w).resolve_left eq
    exact Run.no (decide_eq_false eq) (Run.no (decide_eq_false (Nat.not_lt.mpr mid.1))
      (Run.yes (l := .space) (decide_eq_true mid.2) Run.refl))
  unfold boundary
  split
  · rename_i zero
    refine ⟨setReg (inc s c) R.split (s.regs R.stop), route.trans ?_,
      ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, rfl, rfl⟩
    exact Run.no (decide_eq_false (not_not_intro zero))
      (Run.assign (Run.jump (l := .scan) Run.refl))
  · rename_i nz
    exact ⟨inc s c, route.trans (Run.yes (l := .scan) (decide_eq_true nz) Run.refl),
      ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, rfl, rfl⟩

private theorem ink (read : s.mem (s.regs R.p) = c) (b : Plain c) (w : white c = false) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t 1 ∧
      t.regs R.start = (if s.regs R.start = 0 then s.regs R.p else s.regs R.start) ∧
      t.regs R.stop = t.regs R.p ∧ t.regs R.split = s.regs R.split := by
  obtain ⟨nz, lf, cr, hash⟩ := b
  have route : Run B.scan s B.content (inc s c) := by
    refine (ordinary read nz lf cr).trans (Run.no (decide_eq_false hash) ?_)
    have nw := of_decide_eq_false w
    refine Run.no (decide_eq_false (show c ≠ 32 by omega)) ?_
    by_cases low : c < 9
    · exact Run.yes (l := .content) (decide_eq_true low) Run.refl
    exact Run.no (decide_eq_false low) (Run.no (decide_eq_false (show ¬ c ≤ 13 by omega))
      (Run.label Run.refl))
  split
  · rename_i zero
    refine ⟨setReg (setReg (inc s c) R.start (s.regs R.p)) R.stop (s.regs R.p + 1),
      route.trans ?_, ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, rfl, rfl⟩
    exact Run.no (decide_eq_false (not_not_intro zero)) (Run.assign (Run.label
      (Run.assign (Run.jump (l := .scan) Run.refl))))
  · rename_i nz
    refine ⟨setReg (inc s c) R.stop (s.regs R.p + 1), route.trans ?_,
      ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, rfl, rfl⟩
    exact Run.yes (l := .extend) (decide_eq_true nz) (Run.assign (Run.jump (l := .scan) Run.refl))

theorem whites (data : At s.mem (s.regs R.p) xs) (plain : ∀ c ∈ xs, Plain c)
    (w : ∀ c ∈ xs, white c) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t xs.length ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.stop = s.regs R.stop ∧ boundary t = boundary s := by
  induction xs generalizing s with
  | nil => exact ⟨s, Run.refl, ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨b, bs⟩ := List.forall_mem_cons.mp plain
    obtain ⟨wh, ws⟩ := List.forall_mem_cons.mp w
    obtain ⟨t, path, m, start, stop, split⟩ := space hd b wh
    obtain ⟨u, tail, n, left, right, eq⟩ := ih (s := t) (by rwa [m.mem, m.p]) bs ws
    refine ⟨u, path.trans tail, m.cons n, left.trans start, right.trans stop, eq.trans ?_⟩
    unfold boundary at split ⊢
    rw [split, stop]
    by_cases e : s.regs R.split = 0 <;> simp [e]

/-- Once the first nonwhite byte is seen, `start` stays fixed. Until the
first space, `stop` tracks `p`. The final nonwhite byte fixes `stop` at the
end of the stripped text even if there were spaces in the middle. -/
private theorem more (data : At s.mem (s.regs R.p) xs) (plain : ∀ c ∈ xs, Plain c)
    (live : s.regs R.start ≠ 0) (pos : 0 < s.regs R.p)
    (sync : s.regs R.split = 0 → s.regs R.stop = s.regs R.p)
    (atEnd : xs = [] → s.regs R.stop = s.regs R.p)
    (last : ∀ ys c, xs = ys ++ [c] → white c = false) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t xs.length ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.stop = t.regs R.p ∧
      boundary t = if s.regs R.split = 0 then s.regs R.p + (key xs).length else s.regs R.split := by
  induction xs generalizing s with
  | nil =>
    refine ⟨s, Run.refl, ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, atEnd rfl, ?_⟩
    simp [boundary, key, atEnd rfl]
  | cons c cs ih =>
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨b, bs⟩ := List.forall_mem_cons.mp plain
    have endcs (ys d) (e : cs = ys ++ [d]) := last (c :: ys) d (by rw [e]; rfl)
    cases w : white c with
    | true =>
      obtain ⟨t, path, m, start, _, split⟩ := space hd b w
      have nz : t.regs R.split ≠ 0 := by
        rw [split, boundary]
        split
        · rename_i z; rw [sync z]; exact Nat.ne_of_gt pos
        · assumption
      have ne : cs ≠ [] := by
        rintro rfl
        rw [last [] c rfl] at w; contradiction
      obtain ⟨u, tail, n, left, right, eq⟩ := ih (s := t) (by rwa [m.mem, m.p]) bs
        (by rwa [start]) (by rw [m.p]; omega) (fun z => (nz z).elim)
        (fun e => (ne e).elim) endcs
      refine ⟨u, path.trans tail, m.cons n, left.trans start, right, ?_⟩
      rw [eq, ite_eq_right nz, split, boundary]
      by_cases z : s.regs R.split = 0
      · simp [z, sync z, key, w]
      · simp [z]
    | false =>
      obtain ⟨t, path, m, start, stop, split⟩ := ink hd b w
      rw [ite_eq_right live] at start
      obtain ⟨u, tail, n, left, right, eq⟩ := ih (s := t) (by rwa [m.mem, m.p]) bs
        (by rwa [start]) (by rw [m.p]; omega) (fun _ => stop) (fun _ => stop) endcs
      refine ⟨u, path.trans tail, m.cons n, left.trans start, right, ?_⟩
      rw [eq, split, m.p]
      simp [key, w, Nat.add_assoc, Nat.add_comm 1]

private theorem stripped (data : At s.mem (s.regs R.p) (text row))
    (plain : ∀ c ∈ text row, Plain c) (pos : 0 < s.regs R.p)
    (fresh : s.regs R.start = 0) (zero : s.regs R.split = 0) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t (text row).length ∧
      (text row = [] → t.regs R.start = 0) ∧
      (text row ≠ [] → t.regs R.start = s.regs R.p ∧ t.regs R.stop = t.regs R.p ∧
        boundary t = s.regs R.p + (key (text row)).length) := by
  cases e : text row with
  | nil => exact ⟨s, Run.refl, ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩,
      fun _ => fresh, fun ne => (ne rfl).elim⟩
  | cons c cs =>
    rw [e] at data plain
    have w := text_first e
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨b, bs⟩ := List.forall_mem_cons.mp plain
    obtain ⟨t, path, m, start, stop, split⟩ := ink hd b w
    rw [ite_eq_left fresh] at start
    obtain ⟨u, tail, n, left, right, eq⟩ := more (s := t) (by rwa [m.mem, m.p]) bs
      (by rw [start]; exact Nat.ne_of_gt pos) (by rw [m.p]; omega)
      (fun _ => stop) (fun _ => stop) (fun ys d h => text_last (xs := c :: ys) (by rw [e, h]; rfl))
    refine ⟨u, path.trans tail, m.cons n, by simp, fun _ => ⟨left.trans start, right, ?_⟩⟩
    rw [eq, split, ite_eq_left zero, m.p]
    simp [key, w, Nat.add_assoc, Nat.add_comm 1]

theorem body (data : At s.mem (s.regs R.p) (clean row))
    (plain : ∀ c ∈ clean row, Plain c) (pos : 0 < s.regs R.p)
    (fresh : s.regs R.start = 0) (zero : boundary s = 0) :
    ∃ t, Run B.scan s B.scan t ∧ Move s t (clean row).length ∧
      (text row = [] → t.regs R.start = 0) ∧
      (text row ≠ [] → t.regs R.start = s.regs R.p + (leading row).length ∧
        t.regs R.stop = t.regs R.start + (text row).length ∧
        boundary t = t.regs R.start + (key (text row)).length) := by
  rw [← trim_split row] at data plain
  obtain ⟨a, bc⟩ := At_append.mp data
  obtain ⟨b, c⟩ := At_append.mp bc
  obtain ⟨ah, bch⟩ := List.forall_mem_append.mp plain
  obtain ⟨bh, ch⟩ := List.forall_mem_append.mp bch
  obtain ⟨t, path, m, start, _, eq⟩ := whites a ah (leading_white row)
  have split : t.regs R.split = 0 := by
    have z := eq.trans zero
    unfold boundary at z
    split at z <;> assumption
  obtain ⟨u, mid, n, blank, span⟩ := stripped (s := t) (by rwa [m.p, m.mem]) bh
    (by rw [m.p]; omega) (start.trans fresh) split
  obtain ⟨v, tail, o, left, right, edge⟩ := whites (s := u)
    (by rwa [n.p, m.p, n.mem, m.mem]) ch (trailing_white row)
  refine ⟨v, path.trans (mid.trans tail), ?_, fun e => left.trans (blank e), ?_⟩
  · rw [← trim_split, List.length_append, List.length_append]
    exact m.trans (n.trans o)
  · intro ne
    obtain ⟨p, q, k⟩ := span ne
    rw [left, right, edge, p, q, k, n.p, m.p]
    exact ⟨rfl, rfl, rfl⟩

end Scan
end FormLang.Stage2.ImportsGuest.Line
