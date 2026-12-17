import FormLang.Stage2.HostedFileRun

/-!
# Slot 20: checked paths through `descriptor_stat`, `inspect_stage`, `entry_stat`

Lines 412 to 459 of `bootstrap/files.form`. This layer leaves the two port
responses entirely open. The branch predicates read the actual returned
memories, including the result of command 6, which only runs after a zero
syscall result. `HostedFileStat` instantiates both events with the file ABI.
-/
namespace FormLang.Stage2.HostedFile.Stat
open HostPort

inductive Kind where
  | descriptor | inspect | entry

def start : Kind → Cursor
  | .descriptor => B.descriptor_stat
  | .inspect => B.inspect_stage
  | .entry => B.entry_stat

private def entryArgs (s : St) : St :=
  let a := store (store (store (store s 9980 262) 9981 (s.regs R.parent)) 9983 268867456) 9984 256
  if s.regs R.mode = 1 then store a 9984 0 else a

/-- State at `stat_call`. The entry path uses the pointer already in 9982.
The stage inspection path replaces it with the packed stage name. -/
def prepare (k : Kind) (s : St) : St :=
  match k with
  | .descriptor => store (store (store s 9980 5) 9981 (s.regs R.fd)) 9982 268867456
  | .inspect => entryArgs (store s 9982 268859456)
  | .entry => entryArgs s

private theorem same {x y : Nat} (h : x = y) : decide (x ≠ y) = false :=
  decide_eq_false (fun ne => ne h)

private theorem entry_run (s : St) : Run B.entry_stat s B.stat_call (entryArgs s) [] := by
  refine .slot (.slot ?_)
  refine .slot (.slot ?_)
  by_cases h : s.regs R.mode = 1
  · simp only [entryArgs, ite_eq_left h]
    exact .no (same h) (.slot (.label .refl))
  · simp only [entryArgs, ite_eq_right h]
    exact .yes (decide_eq_true h) .refl

theorem prepare_run (k : Kind) (s : St) : Run (start k) s B.stat_call (prepare k s) [] := by
  cases k with
  | descriptor => exact .slot (.slot (.slot (.jump .refl)))
  | inspect => exact .slot (.label (entry_run _))
  | entry => exact entry_run s

@[simp] theorem prepare_regs (k : Kind) (s : St) : (prepare k s).regs = s.regs := by
  cases k <;> simp only [prepare, entryArgs] <;> first | rfl | split <;> rfl

/-- The result is a descriptor stat or a `newfstatat`, never another
syscall, independently of any dirty argument slots at entry. -/
theorem prepare_op (k : Kind) (s : St) :
    (prepare k s).mem 9980 = 5 ∨ (prepare k s).mem 9980 = 262 := by
  cases k with
  | descriptor => exact .inl rfl
  | inspect | entry => right; simp only [prepare, entryArgs]; split <;> rfl

theorem entry_mem (s : St) :
    (prepare .entry s).mem = Isa.upd (Isa.upd (Isa.upd (Isa.upd s.mem 9980 262)
      9981 (s.regs R.parent)) 9983 268867456) 9984 (if s.regs R.mode = 1 then 0 else 256) := by
  funext i
  by_cases mode : s.regs R.mode = 1
  · by_cases hit : i = 9984 <;> simp [prepare, entryArgs, mode, store, Isa.upd, hit]
  · simp only [prepare, entryArgs, ite_eq_right mode]; rfl

theorem prepare_frame (k : Kind) (s : St) {i : Nat} (off : i < 9980 ∨ 9984 < i) :
    (prepare k s).mem i = s.mem i := by
  have outside : ∀ a, 9980 ≤ a → a ≤ 9984 → i ≠ a := by omega
  cases k <;> by_cases h : s.regs R.mode = 1 <;>
    simp [prepare, entryArgs, store, Isa.upd, outside, h]

/-- Regular file and error continuations. The defaults also specify the
actual execution if a caller enters with an unexpected state number. -/
def accepted (state : Nat) : Cursor :=
  if state = 1 then B.input_entry else if state = 2 then B.input_fd
  else if state = 3 then B.old_entry else if state = 4 then B.stage_fd
  else if state = 5 then B.readback else if state = 7 then B.recheck else B.stage_entry

def rejected (state : Nat) : Cursor :=
  if state = 1 then B.halt else if state = 2 then B.read_error
  else if state = 3 then B.close_parent else if state ≤ 5 then B.abort_stage
  else if state ≤ 7 then B.cleanup else B.close_parent

def absent (state prior : Nat) : Cursor :=
  if state = 3 then B.stage_name else if state ≠ 7 then rejected state
  else if prior = 0 then B.rename else B.cleanup

abbrev enoent : Nat := 18446744073709551614

def dispatch (state prior rc : Nat) (regular : Bool) : Cursor :=
  if regular then accepted state else if rc = enoent then absent state prior else rejected state

/-- Execute a branch and rejoin the two proofs at a calculated cursor. -/
private theorem choose {s : St} {a : NamedControl.Test 21} {l : Label}
    {p q u : Cursor} {P : Prop} [Decidable P]
    (take : Run l.cursor s q s []) (skip : Run p s u s [])
    (test : a.holds s = decide P := by rfl)
    (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s := by hostedFileStaticSite) :
    Run (.branch a l.bytes :: p) s (if P then q else u) s [] := by
  split
  · rename_i h; exact .yes' (test.trans (decide_eq_true h)) safe take
  · rename_i h; exact .no' (test.trans (decide_eq_false h)) safe skip

private theorem rejected_run (s : St) : Run B.stat_error s (rejected (s.regs R.state)) s [] :=
  choose .refl (choose .refl (choose .refl (choose .refl (choose .refl (.jump .refl)))))

private theorem accepted_run (s : St) : Run B.stat_done s (accepted (s.regs R.state)) s [] :=
  choose .refl (choose .refl (choose .refl (choose .refl
    (choose .refl (choose .refl (.jump .refl))))))

private theorem absent_run (s : St) :
    Run B.absent s (absent (s.regs R.state) (s.regs R.prior)) s [] :=
  choose .refl (choose (rejected_run s) (choose .refl (.jump .refl)))

private theorem bounds (m lo hi : Nat) (ok err : Cursor) :
    (if lo ≤ m ∧ m < hi then ok else err) =
    (if m < lo then err else if m ≥ hi then err else ok) := by
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

private theorem check_range (s : St) (i lo hi : Fin (2^64)) (safe : i.val < 33554432) :
    Run (.branch ⟨.load (.lit i), .lt, .lit lo⟩ Label.stat_error.bytes ::
      .branch ⟨.load (.lit i), .ge, .lit hi⟩ Label.stat_error.bytes :: B.stat_done) s
      (if lo.val ≤ s.mem i.val ∧ s.mem i.val < hi.val then accepted (s.regs R.state)
        else rejected (s.regs R.state)) s [] := by
  rw [bounds]
  exact choose (rejected_run s) (choose (rejected_run s) (accepted_run s) rfl
    ⟨⟨trivial, safe⟩, trivial⟩) rfl ⟨⟨trivial, safe⟩, trivial⟩

/-- Command 6 decodes a single four-byte value from the stat result. -/
def modeArgs (s : St) : St :=
  store (store (store (store s 9995 55000) 9996 54003) 9997 1) 9998 4

private theorem regular_run (s : St) (m : Mem) :
    Run B.regular s (if 32768 ≤ m 55000 ∧ m 55000 < 36864
      then accepted (s.regs R.state) else rejected (s.regs R.state))
      (serve (modeArgs s) m) [⟨6, Isa.upd (modeArgs s).mem 9999 6, m⟩] := by
  refine .slot (.slot ?_)
  refine .slot (.slot ?_)
  exact .port m (check_range _ 55000 32768 36864 (by decide))

def finish (s : St) (m : Mem) : St :=
  if s.mem 9987 = 0 then serve (modeArgs s) m
  else if s.regs R.state = 1 ∧ s.mem 9987 = enoent then store s 50008 1 else s

private theorem reply_run (s : St) (m : Mem) :
    Run B.stat_reply s (dispatch (s.regs R.state) (s.regs R.prior) (s.mem 9987)
      (decide (s.mem 9987 = 0 ∧ 32768 ≤ m 55000 ∧ m 55000 < 36864))) (finish s m)
      (if s.mem 9987 = 0 then [⟨6, Isa.upd (modeArgs s).mem 9999 6, m⟩] else []) := by
  by_cases ok : s.mem 9987 = 0
  · simp only [finish, dispatch, ok, ite_true, true_and, decide_eq_true_eq,
      ite_eq_right (show 0 ≠ enoent by decide)]
    exact .yes' (decide_eq_true ok) ⟨⟨trivial, of_decide_eq_true rfl⟩, trivial⟩ (regular_run s m)
  refine .no' (decide_eq_false ok) ⟨⟨trivial, of_decide_eq_true rfl⟩, trivial⟩ ?_
  simp only [finish, dispatch, decide_eq_true_eq, ok, false_and, ite_false]
  by_cases miss : s.mem 9987 = enoent
  · refine .no' (same miss) ⟨⟨trivial, of_decide_eq_true rfl⟩, trivial⟩ ?_
    simp only [miss, ite_true, and_true]
    by_cases first : s.regs R.state = 1
    · rw [ite_eq_left first, first]
      exact .no (same first) (.slot (.jump .refl))
    · rw [ite_eq_right first]
      exact .yes (decide_eq_true first) (absent_run s)
  · rw [ite_eq_right miss, ite_eq_right (fun h => miss h.2)]
    exact .yes' (decide_eq_true miss) ⟨⟨trivial, of_decide_eq_true rfl⟩, trivial⟩ (rejected_run s)

/-- Raw checked execution for arbitrary response memories. No branch or
result slot is postulated. In particular `m` is irrelevant on failure. -/
theorem raw (k : Kind) (s : St) (a m : Mem) :
    let u := serve (prepare k s) a
    Run (start k) s (dispatch (s.regs R.state) (s.regs R.prior) (a 9987)
      (decide (a 9987 = 0 ∧ 32768 ≤ m 55000 ∧ m 55000 < 36864))) (finish u m)
      (⟨4, Isa.upd (prepare k s).mem 9999 4, a⟩ ::
        if a 9987 = 0 then [⟨6, Isa.upd (modeArgs u).mem 9999 6, m⟩] else []) := by
  have tail := reply_run (serve (prepare k s) a) m
  have regs : (serve (prepare k s) a).regs = s.regs := prepare_regs k s
  rw [regs] at tail
  exact (prepare_run k s).trans (.port a tail)

end FormLang.Stage2.HostedFile.Stat
