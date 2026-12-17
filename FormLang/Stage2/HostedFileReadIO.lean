import FormLang.Stage2.HostedFileReadOpen

/-!
# Slot 20: the overrun probe and both close paths

A read can change the whole private input region, including on error.
The caller cells are still intact before *every* event and after the
close. Neither an identity error nor a failed `read` skips the close, and
an unsuccessful close is not retried. Only a zero close result following
an exact count can reach `unpack_data` or `success`.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort
open Clean (reply closeArgs)

variable {s : St} {o : ReadReplies}

theorem bounds (hAccept : accepted s o = true) : o.entry.fields.size ≤ 8388608 ∧
    HostPacking.Width (s.regs R.width) ∧ 100000 ≤ s.regs R.data ∧
    s.regs R.data + count s o ≤ 10000000 ∧ o.entry.fields.size = s.regs R.width * count s o := by
  obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp (accepted_iff.mp hAccept).2.2
  obtain ⟨cap, width, lo, _, hi, size, _⟩ := HostPacking.measure_exact.mp eq
  rw [count, eq]; exact ⟨cap, width, lo, hi, size⟩

private def readArgs (u : St) : St :=
  store (store (store (store u 9980 0) 9981 (u.regs R.fd)) 9982 348435456) 9983 (u.regs R.size + 1)

private theorem read_run (u : St) (r : Reply) (cap : u.regs R.size ≤ 8388608) :
    Run B.read_bytes u (if r.rc = u.regs R.size then B.read_close else B.read_error)
      (reply (readArgs u) r) [sys (readArgs u) r] := by
  have safe : u.regs R.size + 1 < 2^64 := by omega
  have load : 9987 < 33554432 := by decide
  refine .slot (.slot (.slot ?_))
  refine .store' (show 9983 ≠ 9999 by decide)
    ⟨trivial, ⟨trivial, trivial, safe⟩, show 9983 < 33554432 by decide⟩ (.sys r ?_)
  split
  · rename_i eq; exact .no' (decide_eq_false (not_not_intro eq)) ⟨⟨trivial, load⟩, trivial⟩ .refl
  · rename_i ne; exact .yes' (decide_eq_true ne) ⟨⟨trivial, load⟩, trivial⟩ .refl

private theorem word (u : St) (r : Reply) {i : Nat} (off : i ≠ 9987) :
    (reply (readArgs u) r).mem i = if 10000000 ≤ i ∧ i < 12000000 then r.words i
      else (sys (readArgs u) r).before i := by
  change (if i = 9987 then r.rc else kernel (sys (readArgs u) r).before r i) = _
  rw [ite_eq_right off, kernel, show (sys (readArgs u) r).before 9980 = 0 from rfl,
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private theorem read_keeps (u : St) (r : Reply) {i : Nat} (slots : i < 9980 ∨ 9999 < i)
    (away : i < 10000000 ∨ 12000000 ≤ i) :
    Keeps u (reply (readArgs u) r) [sys (readArgs u) r] i := by
  have off : ∀ j, 9980 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have before : (sys (readArgs u) r).before i = u.mem i := by simp [sys, readArgs, store, Isa.upd, off]
  refine ⟨?_, fun _ mem => by cases List.mem_singleton.mp mem; exact before⟩
  rw [word u r (by omega), ite_eq_right (by omega), before]

private abbrev Full (o : ReadReplies) := checked o = true ∧ o.input.rc = o.entry.fields.size

private theorem probe (s u : St) (o : ReadReplies) (h : Ready s o u) (fd : u.regs R.fd = o.openRead.rc)
    (cap : o.entry.fields.size ≤ 8388608) :
    ∃ v es, Block (ioStart o) u (if Full o then B.read_close else B.read_error) v es
      (if checked o then [.io .input o.openRead.rc o.entry.fields.size o.input] else []) ∧
      v.regs = u.regs ∧ v.mem 50007 = u.mem 50007 ∧ v.mem 50008 = u.mem 50008 ∧
      (checked o = true → bytes v.mem 10000000 o.entry.fields.size =
        bytes o.input.words 10000000 o.entry.fields.size) := by
  by_cases miss : checked o = false
  · simp only [Full, ioStart, miss, Bool.false_eq_true, false_and, ite_false, false_implies]
    exact ⟨u, [], .silent .refl (fun _ => rfl), rfl, rfl, rfl, trivial⟩
  · have hit : checked o = true := by simpa using miss
    simp only [Full, ioStart, hit, true_and, ite_true]
    have step := read_run u o.input (h.size ▸ cap)
    rw [h.size] at step
    have recd : Recorded (sys (readArgs u) o.input) (.io .input (u.regs R.fd) (u.regs R.size) o.input) :=
      .io _ _ _ _ _ rfl
    rw [fd, h.size] at recd
    refine ⟨_, _, ⟨step, .single recd, fun p => read_keeps u _ p.slots p.buf⟩, rfl,
      (read_keeps u _ (by decide) (by decide)).frame, (read_keeps u _ (by decide) (by decide)).frame, ?_⟩
    intro _
    apply bytes_eq
    intro i hi
    rw [word _ _ (by omega), ite_eq_left (by omega)]

private theorem close_keeps (v : St) (r : Reply) {i : Nat} (slots : i < 9980 ∨ 9999 < i) :
    Keeps v (reply (closeArgs v) r) [sys (closeArgs v) r] i := by
  apply Clean.plain_keeps _ _ (by exact of_decide_eq_true rfl) slots
  simp only [closeArgs, store, Isa.upd, ite_eq_right (show i ≠ 9980 by omega),
    ite_eq_right (show i ≠ 9981 by omega)]

private theorem close_run (v : St) (r : Reply) :
    Run B.read_close v (if r.rc = 0 then if v.regs R.count = 0 then B.success else B.unpack_data
      else B.halt) (reply (closeArgs v) r) [sys (closeArgs v) r] := by
  have load : 9987 < 33554432 := by decide
  refine .slot (.slot (.sys r ?_))
  split
  · rename_i done
    refine .no' (decide_eq_false (not_not_intro done)) ⟨⟨trivial, load⟩, trivial⟩ ?_
    split
    · rename_i empty; exact .yes (decide_eq_true empty) .refl
    · rename_i nz; exact .no (decide_eq_false nz) .refl
  · rename_i failed; exact .yes' (decide_eq_true failed) ⟨⟨trivial, load⟩, trivial⟩ .refl

def finish (s : St) (o : ReadReplies) : Cursor :=
  if ok s o then if count s o = 0 then B.success else B.unpack_data else B.halt

private theorem close (s v : St) (o : ReadReplies) (hAccept : accepted s o = true)
    (valid : o.openRead.rc ≤ 2147483647) (h : Ready s o v) (fd : v.regs R.fd = o.openRead.rc) :
    Block (if Full o then B.read_close else B.read_error) v (finish s o) (reply (closeArgs v) o.close)
      [sys (closeArgs v) o.close] [.io .close o.openRead.rc o.entry.fields.size o.close] := by
  have log := Clean.close_rec v o.close
  rw [fd, h.size] at log
  refine ⟨?_, log, fun p => close_keeps v _ p.slots⟩
  have guard : ok s o = true ↔ Full o ∧ o.close.rc = 0 := by
    simp only [ok, reached, hAccept, valid, Bool.and_eq_true, decide_eq_true_eq, true_and, Full]
  by_cases full : Full o
  · rw [ite_eq_left full]
    simp only [finish, guard, and_iff_right full]
    have path := close_run v o.close
    rw [h.count] at path; exact path
  · rw [ite_eq_right full, finish, ite_eq_right (fun hit => full (guard.mp hit).1)]
    exact .slot (.slot (.sys _ (.jump .refl)))

private theorem io (s u : St) (o : ReadReplies) (hAccept : accepted s o = true)
    (valid : o.openRead.rc ≤ 2147483647) (h : Ready s o u) (fd : u.regs R.fd = o.openRead.rc) :
    ∃ t es, Block (ioStart o) u (finish s o) t es (ioActions o) ∧ Ready s o t ∧
      t.mem 50007 = u.mem 50007 ∧ t.mem 50008 = u.mem 50008 ∧
      (ok s o = true → bytes t.mem 10000000 o.entry.fields.size =
        bytes o.input.words 10000000 o.entry.fields.size) := by
  obtain ⟨v, es, step, regs, diag, bit, payload⟩ := probe s u o h fd (bounds hAccept).1
  have ready : Ready s o v := h.copy (fun i _ _ => congrFun regs i)
  have tail := close s v o hAccept valid ready ((congrFun regs R.fd).trans fd)
  have kept := Clean.close_report v o.close
  refine ⟨_, _, step.trans tail, ready.copy (fun _ _ _ => rfl),
    (congrArg Report.error kept).trans diag, (congrArg Report.missing kept).trans bit, ?_⟩
  intro hit
  simp only [ok, Bool.and_eq_true] at hit
  have good : checked o = true := (reached_iff.mp hit.1.1).2.2
  refine Eq.trans (bytes_eq ?_) (payload good)
  intro i _; exact (close_keeps v o.close (.inr (by omega))).frame

/-- The entire path up to the only possible write to caller data. In
particular, no rejected path can reach a transfer into the caller. -/
structure Prefix (s : St) (o : ReadReplies) (t : St) (es : List Event) : Prop where
  block : Block B.input s (finish s o) t es (prefixActions s o)
  missing : t.mem 50008 = if o.entry.rc = Stat.enoent then 1 else 0
  failed : ok s o = false → t.mem 50007 = error s o
  ready : ok s o = true → Ready s o t
  payload : ok s o = true → bytes t.mem 10000000 o.entry.fields.size =
    bytes o.input.words 10000000 o.entry.fields.size

private theorem afterEntry {u : St} {es : List Event} (start : Entry s o u es)
    (hAccept : accepted s o = true) : ∃ t fs, Prefix s o t fs := by
  obtain ⟨v, fs, opened⟩ := openRead s u o (start.ready hAccept)
  have a := start.block
  have b := opened.block
  rw [ite_eq_left hAccept] at a
  have err (fail : ok s o = false) : v.mem 50007 = error s o := by
    obtain ⟨regular, small, fit⟩ := accepted_iff.mp hAccept
    rw [opened.error, error, ite_eq_left regular, ite_eq_right (Nat.not_lt.mpr small),
      ite_eq_left fit, fail, ite_eq_right (show ¬ false = true by decide)]
  have flag := opened.missing.trans start.missing
  by_cases bad : o.openRead.rc > 2147483647
  · have reject : ok s o = false := by simp [ok, reached, Nat.not_le.mpr bad]
    rw [ite_eq_left bad] at b
    refine ⟨v, es ++ fs, ?_, flag, err, by simp [reject], by simp [reject]⟩
    simp only [finish, reject, Bool.false_eq_true, ite_false, prefixActions, hAccept, ite_true,
      ite_eq_left bad, List.append_nil]
    exact a.trans b
  obtain ⟨t, gs, c, ready, diag, bit, payload⟩ :=
    io s v o hAccept (Nat.le_of_not_gt bad) opened.ready opened.fd
  rw [ite_eq_right bad] at b
  refine ⟨t, es ++ (fs ++ gs), ?_, bit.trans flag, fun fail => diag.trans (err fail), fun _ => ready, payload⟩
  rw [prefixActions, ite_eq_left hAccept, ite_eq_right bad]
  exact a.trans (b.trans c)

theorem Entry.toPrefix {u : St} {es : List Event} (start : Entry s o u es) : ∃ t fs, Prefix s o t fs := by
  cases hAccept : accepted s o with
  | true => exact afterEntry start hAccept
  | false =>
    have reject : ok s o = false := by simp [ok, reached, hAccept]
    refine ⟨u, es, ?_, start.missing, fun _ => start.failed hAccept, by simp [reject], by simp [reject]⟩
    have a := start.block
    simp only [finish, prefixActions, reject, hAccept, Bool.false_eq_true, ite_false, List.append_nil] at a ⊢
    exact a

end FormLang.Stage2.HostedFile.Read
