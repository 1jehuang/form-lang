import FormLang.Stage2.HostedFileDataContract
import FormLang.Stage2.HostedFileDataLoops

/-!
# Slot 20: checked steps through a staged write and readback

Lines 291 to 345, leaving the command-4 response memories open. `Stat.run`
supplies the intervening descriptor stat at the next layer. The success
edge stops **before** the normal close, and the other edge stops before
`abort_stage` closes the descriptor.
-/
namespace FormLang.Stage2.HostedFile.Data.Stage
open HostPort

/-- State after recording the original descriptor identity. -/
def initial (s : St) : St :=
  store (setReg (setReg (setReg s R.created 1) R.stageDev (s.mem 54000))
    R.stageIno (s.mem 54001)) 50007 8

def retest (s : St) : St := setReg (store s 50007 9) R.state 5

theorem initial_run (s : St) : Run B.stage_fd s B.write (initial s) [] := by
  refine .assign' trivial (.assign' ⟨trivial,show 54000 < 33554432 by decide⟩ ?_)
  exact .assign' ⟨trivial,show 54001 < 33554432 by decide⟩ (.slot .refl)

theorem retest_run (s : St) : Run B.synced s B.descriptor_stat (retest s) [] :=
  .slot (.assign (.jump .refl))

def writeArgs (s : St) : St :=
  store (store (store (store s 9980 1) 9981 (s.regs R.fd)) 9982 348435456) 9983 (s.regs R.size)

def chmodArgs (s : St) : St :=
  store (store (store s 9980 91) 9981 (s.regs R.fd)) 9982
    ((writeMode (s.regs R.mode)).expected - 32768)

def syncArgs (s : St) : St := store (store s 9980 74) 9981 (s.regs R.fd)

def preadArgs (s : St) : St :=
  store (store (store (store (store s 9980 17) 9981 (s.regs R.fd)) 9982 364435456)
    9983 (s.regs R.size)) 9984 0

private theorem miss {x y : Nat} (eq : x = y) : decide (x ≠ y) = false :=
  decide_eq_false (not_not_intro eq)

private theorem overwrite (s : St) (x y : Nat) :
    store (store s 9982 x) 9982 y = store s 9982 y := by
  refine NamedScalar.State.ext rfl ?_
  funext i
  by_cases h : i = 9982 <;> simp [store,Isa.upd,h]

/-- The earlier literal mode stores are executed, not dropped from the path. -/
private theorem chmod_args (s : St) : Run B.set_mode s B.chmod (chmodArgs s) [] := by
  let u := store (store s 9980 91) 9981 (s.regs R.fd)
  unfold chmodArgs writeMode
  refine .slot (.slot (.slot ?_))
  by_cases reg : s.regs R.mode = 3
  · rw [ite_eq_left reg]
    exact .yes (decide_eq_true reg) .refl
  rw [ite_eq_right reg]
  refine .no (decide_eq_false reg) (.slot ?_)
  by_cases exe : s.regs R.mode = 4
  · rw [ite_eq_left exe]
    change Run _ (store (store u 9982 384) 9982 448) _ _ _
    rw [overwrite]
    exact .yes (decide_eq_true exe) .refl
  rw [ite_eq_right exe]
  refine .no (decide_eq_false exe) (.slot (.label ?_))
  change Run _ (store (store (store u 9982 384) 9982 448) 9982 420) _ _ _
  rw [overwrite, overwrite]
  exact .refl

private theorem check_slot {s : St} {p : Cursor} {k : Fin (2^64)}
    {e : NamedScalar.Expr 21 true} (bound : k.val < 33554432) (safe : SafeExpr e s) :
    Run (.branch ⟨.load (.lit k),.ne,e⟩ Label.abort_stage.bytes :: p) s
      (if s.mem k.val = e.eval s then p else B.abort_stage) s [] := by
  split
  · rename_i h; exact .no' (miss h) ⟨⟨trivial,bound⟩,safe⟩ .refl
  · rename_i h; exact .yes' (decide_eq_true h) ⟨⟨trivial,bound⟩,safe⟩ .refl

theorem write_run (s : St) (m : Mem) :
    Run B.write s (if m 9987 = s.regs R.size then B.set_mode else B.abort_stage)
      (serve (writeArgs s) m) [⟨4, Isa.upd (writeArgs s).mem 9999 4, m⟩] := by
  refine .slot (.slot ?_)
  refine .slot (.slot (.port m ?_))
  exact check_slot (show 9987 < 33554432 by decide) trivial

theorem chmod_run (s : St) (m : Mem) :
    Run B.set_mode s (if m 9987 = 0 then B.sync else B.abort_stage)
      (serve (chmodArgs s) m) [⟨4, Isa.upd (chmodArgs s).mem 9999 4, m⟩] := by
  refine (chmod_args s).trans (.port m ?_)
  exact check_slot (show 9987 < 33554432 by decide) trivial

theorem sync_run (s : St) (m : Mem) :
    Run B.sync s (if m 9987 = 0 then B.synced else B.abort_stage)
      (serve (syncArgs s) m) [⟨4, Isa.upd (syncArgs s).mem 9999 4, m⟩] := by
  refine .slot (.slot (.port m ?_))
  exact check_slot (show 9987 < 33554432 by decide) trivial

private theorem set_q (s : St) (x y : Nat) :
    setReg (setReg s R.q x) R.q y = setReg s R.q y := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases h : i = R.q <;> simp [setReg,h]

private theorem permissions_run (s : St) : Run (B.readback.drop 3) s B.permissions
    (setReg s R.q (writeMode (s.regs R.mode)).expected) [] := by
  unfold writeMode
  refine .assign ?_
  by_cases reg : s.regs R.mode = 3
  · rw [ite_eq_left reg]
    exact .yes (decide_eq_true reg) .refl
  rw [ite_eq_right reg]
  refine .no (decide_eq_false reg) (.assign ?_)
  change Run _ (setReg (setReg s R.q 33152) R.q 33216) _ _ _
  rw [set_q]
  by_cases exe : s.regs R.mode = 4
  · rw [ite_eq_left exe]
    exact .yes (decide_eq_true exe) .refl
  rw [ite_eq_right exe]
  refine .no (decide_eq_false exe) (.assign (.label ?_))
  change Run _ (setReg (setReg s R.q 33216) R.q 33188) _ _ _
  rw [set_q]
  exact .refl

def info (s : St) : Bool :=
  decide (s.mem 54000 = s.regs R.stageDev ∧ s.mem 54001 = s.regs R.stageIno ∧
    s.mem 54006 = s.regs R.size ∧ s.mem 55000 = (writeMode (s.regs R.mode)).expected)

private theorem require_field {s : St} {p : Cursor} {k : Fin (2^64)} {r : Fin 21}
    {P : Prop} [Decidable P] (bound : k.val < 33554432)
    (next : ∃ u, Run p s (if P then B.pread else B.abort_stage) u [] ∧
      u.mem = s.mem ∧ ∀ i, i ≠ R.q → u.regs i = s.regs i) :
    ∃ u, Run (.branch ⟨.load (.lit k),.ne,.reg r⟩ Label.abort_stage.bytes :: p) s
      (if s.mem k.val = s.regs r ∧ P then B.pread else B.abort_stage) u [] ∧
      u.mem = s.mem ∧ ∀ i, i ≠ R.q → u.regs i = s.regs i := by
  by_cases eq : s.mem k.val = s.regs r
  · simp only [and_iff_right eq]
    obtain ⟨u,run,frame⟩ := next
    exact ⟨u,.no' (miss eq) ⟨⟨trivial,bound⟩,trivial⟩ run,frame⟩
  · rw [ite_eq_right (fun h => eq h.1)]
    exact ⟨s,.yes' (decide_eq_true eq) ⟨⟨trivial,bound⟩,trivial⟩ .refl,rfl,fun _ _ => rfl⟩

/-- Test identity and size before touching `q`, then compare the unpacked
low 32 bits of the mode with the chosen *complete* regular-file mode. -/
theorem readback_run (s : St) :
    ∃ u, Run B.readback s (if info s then B.pread else B.abort_stage) u [] ∧
      u.mem = s.mem ∧ ∀ i, i ≠ R.q → u.regs i = s.regs i := by
  simp only [info,decide_eq_true_eq]
  refine require_field (show 54000 < 33554432 by decide) ?_
  refine require_field (show 54001 < 33554432 by decide) ?_
  refine require_field (show 54006 < 33554432 by decide) ?_
  refine ⟨setReg s R.q (writeMode (s.regs R.mode)).expected, (permissions_run s).thenSilent ?_,
    rfl, fun i h => ite_eq_right h⟩
  exact check_slot (show 55000 < 33554432 by decide) trivial

/-- The source tests the return count first. A short return does not
enter `compare`, even if the private buffers happen to agree. -/
theorem pread_run (s : St) (m : Mem) (room : s.regs R.last < 2000000) :
    ∃ u, Run B.pread s
      (if m 9987 = s.regs R.size ∧ agree (serve (preadArgs s) m) then B.close_stage else B.abort_stage)
      u [⟨4, Isa.upd (preadArgs s).mem 9999 4, m⟩] ∧ u.mem = m ∧
      ∀ i, i ≠ R.p → u.regs i = s.regs i := by
  by_cases count : m 9987 = s.regs R.size
  · simp only [and_iff_right count]
    obtain ⟨k, loop⟩ := compare_run (serve (preadArgs s) m) room
    refine ⟨setReg (serve (preadArgs s) m) R.p k, ?_, rfl, fun i h => ite_eq_right h⟩
    refine .slot (.slot (.slot ?_))
    exact .slot (.slot (.port m (.no' (miss count) ⟨⟨trivial,show 9987 < 33554432 by decide⟩,trivial⟩
      (.assign (.label loop)))))
  · rw [ite_eq_right (fun h => count h.1)]
    refine ⟨serve (preadArgs s) m, ?_, rfl, fun _ _ => rfl⟩
    refine .slot (.slot (.slot ?_))
    exact .slot (.slot (.port m (.yes' (decide_eq_true count)
      ⟨⟨trivial,show 9987 < 33554432 by decide⟩,trivial⟩ .refl)))

end FormLang.Stage2.HostedFile.Data.Stage
