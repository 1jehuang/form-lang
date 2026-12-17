import FormLang.Stage2.HostedFileCleanFrame

/-!
# Slot 20: entry identity and best-effort cleanup

After a successful exclusive create the first failed descriptor stat has no
saved identity, so cleanup goes directly to unlink. After an identity was
recorded, even a failed close does not authorize unlink of a different
inode. Neither unlink nor parent release can rewrite the caller's report.
-/
namespace FormLang.Stage2.HostedFile.Clean
open HostPort
open NativeFileProtocol (Identity)

def stageId (s : St) : Identity := (s.regs R.stageDev,s.regs R.stageIno)

def known (s : St) : Option Identity := if s.regs R.created = 0 then none else some (stageId s)

def releaseOps (parent : Nat) (c : CleanReplies) : List Action := [.meta (.release parent) c.release]

def unlinkOps (parent : Nat) (c : CleanReplies) : List Action :=
  .meta (.unlink parent) c.unlink :: releaseOps parent c

def same (id : Identity) (r : Reply) : Bool := r.regular && decide (r.fields.id = id)

def cleanupOps (parent : Nat) (saved : Option Identity) (c : CleanReplies) : List Action :=
  match saved with
  | none => unlinkOps parent c
  | some id => statActions (.sibling parent) c.inspect ++
      if same id c.inspect then unlinkOps parent c else releaseOps parent c

def abortOps (parent fd size : Nat) (saved : Option Identity) (c : CleanReplies) : List Action :=
  closeOps fd size c.close ++ cleanupOps parent saved c

private def releaseArgs (s : St) := store (store s 9980 3) 9981 (s.regs R.parent)

private def unlinkArgs (s : St) :=
  store (store (store (store s 9980 263) 9981 (s.regs R.parent)) 9982 268859456) 9983 0

theorem release (s : St) (c : CleanReplies) :
    Done B.close_parent s (releaseOps (s.regs R.parent) c) (report s.mem) := by
  have dry : Plain (releaseArgs s) := of_decide_eq_true rfl
  refine ⟨reply (releaseArgs s) c.release,[sys (releaseArgs s) c.release],
    .slot (.slot (.sys _ (.jump .refl))),.single (.meta _ _ _ rfl),
    plain_frame _ _ dry ?_,plain_report _ _ dry⟩
  intro i off
  have away : ∀ a, 9980 ≤ a → a ≤ 9999 → i ≠ a := by have := off.1; omega
  simp [releaseArgs,store,Isa.upd,away]

theorem unlink (s : St) (c : CleanReplies) :
    Done B.unlink s (unlinkOps (s.regs R.parent) c) (report s.mem) := by
  let a := unlinkArgs s
  have dry : Plain a := of_decide_eq_true rfl
  have front : Run B.unlink s B.close_parent (reply a c.unlink) [sys a c.unlink] :=
    .slot (.slot (.slot (.slot (.sys _ (.label .refl)))))
  have record : Records [sys a c.unlink] [.meta (.unlink (s.regs R.parent)) c.unlink] :=
    .single (.meta _ _ _ rfl)
  have tail := release (reply a c.unlink) c
  rw [plain_report _ _ dry] at tail
  refine tail.prepend front record (plain_frame _ _ dry ?_)
  intro i off
  have away : ∀ b, 9980 ≤ b → b ≤ 9999 → i ≠ b := by have := off.1; omega
  simp [a,unlinkArgs,store,Isa.upd,away]

theorem choose {s : St} {a : NamedControl.Test 21} {l : Label} {p q u : Cursor}
    {P : Prop} [Decidable P] (hit : Run l.cursor s q s []) (miss : Run p s u s [])
    (holds : a.holds s = decide P := by rfl)
    (safe : SafeExpr a.lhs s ∧ SafeExpr a.rhs s := by hostedFileStaticSite) :
    Run (.branch a l.bytes :: p) s (if P then q else u) s [] := by
  split
  · rename_i yes; exact .yes' (holds.trans (decide_eq_true yes)) safe hit
  · rename_i no; exact .no' (holds.trans (decide_eq_false no)) safe miss

theorem identity_test (a b d e : Nat) (hit miss : Cursor) :
    (if (a,b) = (d,e) then hit else miss) =
      (if a ≠ d then miss else if b ≠ e then miss else hit) := by
  by_cases x : a = d <;> by_cases y : b = e <;> simp [x,y]

theorem mismatch {s : St} {l : Label} {p u : Cursor} {k : Fin (2^64)} {r : Fin 21}
    {i : Nat} (miss : Run p s u s []) (word : k.val = i := by rfl)
    (safe : i < 33554432 := by decide) :
    Run (.branch ⟨.load (.lit k),.ne,.reg r⟩ l.bytes :: p) s
      (if s.mem i ≠ s.regs r then l.cursor else u) s [] := by
  subst i
  exact choose .refl miss rfl ⟨⟨trivial,safe⟩,trivial⟩

private theorem identify_raw (s : St) :
    Run B.stage_entry s (if s.mem 54000 ≠ s.regs R.stageDev then B.close_parent else
      if s.mem 54001 ≠ s.regs R.stageIno then B.close_parent else
      if s.regs R.state = 8 then B.unlink else B.stage_checked) s [] :=
  mismatch (l := .close_parent) (mismatch (l := .close_parent) (choose .refl .refl))

private theorem identify (s : St) :
    Run B.stage_entry s (if (s.mem 54000,s.mem 54001) = stageId s then
      if s.regs R.state = 8 then B.unlink else B.stage_checked else B.close_parent) s [] := by
  rw [stageId,identity_test]
  exact identify_raw s

/-- The same comparisons are reached from normal verification (state 6)
and cleanup (state 8). Their stat-error continuations are *different*. -/
theorem inspect (s : St) (r : Reply) (state : s.regs R.state = 6 ∨ s.regs R.state = 8) :
    Run B.inspect_stage s
      (if same (stageId s) r then (if s.regs R.state = 8 then B.unlink else B.stage_checked)
       else if r.regular ∨ s.regs R.state = 8 then B.close_parent else B.cleanup)
      (Stat.out .inspect s r) (Stat.events .inspect s r) := by
  have check := Stat.run .inspect s r
  by_cases ok : r.regular = true
  · have entry : Stat.target s r = B.stage_entry := by
      rcases state with six | eight
      · rw [Stat.target_six _ _ six,ite_eq_left ok]
      · rw [Stat.target_eight _ _ eight,ite_eq_left ok]
    rw [entry] at check
    have cmp := identify (Stat.out .inspect s r)
    simp only [Stat.dev,Stat.ino,stageId,Stat.regs] at cmp
    simp only [same,ok,Bool.true_and,decide_eq_true_eq, true_or,ite_true]
    exact check.thenSilent cmp
  rcases state with six | eight
  · rw [Stat.target_six _ _ six,ite_eq_right ok] at check
    simp only [same,Bool.and_eq_true,ok,six]
    exact check
  · rw [Stat.target_eight _ _ eight,ite_eq_right ok] at check
    simp only [same,Bool.and_eq_true,ok,eight,or_true,ite_true]
    exact check

private theorem recheck (s : St) (c : CleanReplies) (nofollow : s.regs R.mode ≠ 1)
    (eight : s.regs R.state = 8) :
    Done B.inspect_stage s (cleanupOps (s.regs R.parent) (some (stageId s)) c) (report s.mem) := by
  have front := inspect s c.inspect (.inr eight)
  rw [ite_eq_left eight,ite_eq_left (Or.inr eight)] at front
  have record := Stat.sibling_records s c.inspect nofollow
  have frame := stat_frame .inspect s c.inspect
  have rep := stat_report .inspect s c.inspect (by omega)
  rw [cleanupOps,←rep]
  by_cases matchId : same (stageId s) c.inspect = true
  · rw [ite_eq_left matchId] at front ⊢
    have tail := unlink (Stat.out .inspect s c.inspect) c
    rw [Stat.regs] at tail
    exact tail.prepend front record frame
  · rw [ite_eq_right matchId] at front ⊢
    have tail := release (Stat.out .inspect s c.inspect) c
    rw [Stat.regs] at tail
    exact tail.prepend front record frame

theorem cleanup (s : St) (c : CleanReplies) (nofollow : s.regs R.mode ≠ 1) :
    Done B.cleanup s (cleanupOps (s.regs R.parent) (known s) c) (report s.mem) := by
  rw [known]
  split
  · rename_i fresh
    exact (unlink s c).jump (.yes (decide_eq_true fresh) .refl)
  · rename_i saved
    have tail := recheck (setReg s R.state 8) c nofollow rfl
    exact tail.silent (.no (decide_eq_false saved) (.assign (.jump .refl))) (fun _ _ => rfl)

theorem abort (s : St) (c : CleanReplies) (nofollow : s.regs R.mode ≠ 1) :
    Done B.abort_stage s (abortOps (s.regs R.parent) (s.regs R.fd) (s.regs R.size) (known s) c)
      (report s.mem) := by
  have front : Run B.abort_stage s B.cleanup (reply (closeArgs s) c.close) [sys (closeArgs s) c.close] :=
    .slot (.slot (.sys _ (.label .refl)))
  have tail := cleanup (reply (closeArgs s) c.close) c nofollow
  rw [close_report] at tail
  exact tail.prepend front (close_rec s c.close) (close_frame s c.close)

end FormLang.Stage2.HostedFile.Clean
