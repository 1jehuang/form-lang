import FormLang.Stage2.ModuleGuestBlocked
import FormLang.Stage2.ModuleGuestRootWalk

/-! A non-Sys byte in a Sys program reaches `invalid`. A named program
never enters this loop. Valid bytes and entire valid rows use the same
step and advancement paths as the successful scanner. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s : St} {xs line : Cells} {c : Nat}

private theorem missTests {letters : List (Fin (2 ^ 64))}
    (miss : s.regs R.ch ∉ letters.map Fin.val)
    (digit : ¬ (48 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 57)) : Run (opTests letters) s B.invalid s := by
  induction letters with
  | nil =>
    by_cases low : s.regs R.ch < 48
    · exact .yes (decide_eq_true low) .refl
    exact .no (decide_eq_false low) (.yes (decide_eq_true (show 57 < s.regs R.ch by omega)) .refl)
  | cons c xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    exact .no (decide_eq_false miss.1) (ih miss.2)

private theorem missOpcode (miss : opcode (s.regs R.ch) ≠ true) :
    Run (B.sys.drop 5) s B.invalid s := by
  simp only [opcode,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,ne_eq,not_or] at miss
  exact missTests (letters := [65,70,73,76,77,80,82,83,84,87]) miss.2 miss.1

private theorem badByte (live : s.regs R.p < s.regs R.stop) (hd : s.mem (s.regs R.p) = c)
    (bad : ¬ (space c = true ∨ opcode c = true)) : Blocked B.sys s := by
  subst c
  let u := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.p (s.regs R.p + 1)
  let t := store u 5001 1
  have big : ¬ s.mem (s.regs R.p) ≤ 32 := fun h => bad (.inl (decide_eq_true h))
  have miss : opcode (t.regs R.ch) ≠ true := fun h => bad (.inr h)
  have path : Run B.sys s B.invalid t := .no (decide_eq_false (Nat.not_le.mpr live))
    (.assign (.assign (.no (decide_eq_false big) (.store (missOpcode miss)))))
  exact Blocked.invalid.before path rfl rfl

private theorem badSys (lo : 5001 < s.regs R.p) (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (bad : ¬ SysChars xs) : Blocked B.sys s := by
  induction xs generalizing s with
  | nil => exact False.elim (bad (by simp [SysChars]))
  | cons c xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    by_cases valid : space c = true ∨ opcode c = true
    · obtain ⟨u,step⟩ := sysStep (s := s) (by omega) hd valid
      have bytes : At u.mem (u.regs R.p) xs := by
        rw [step.p]; exact At_frame tl (fun a l _ => step.frame a (by omega))
      have fail := ih (by rw [step.p]; omega) bytes
        (by rw [step.p,step.regs _ (by decide) (by decide)]; omega)
        (fun rest => bad (List.forall_mem_cons.mpr ⟨valid,rest⟩))
      exact fail.before step.run (step.frame _ (by decide)) (step.frame _ (by decide))
    exact badByte (by omega) hd valid

private theorem sysKind (lang : select s line ≠ 2) : s.regs R.kind ≠ 2 := by
  intro named
  apply lang
  simp [select,named]

private theorem badBody {sep : Nat} (ok : Clean line) (ord : ordinary line = true)
    (endCh : sep = 10 ∨ sep = 0) (data : At s.mem (s.regs R.line) (line ++ [sep]))
    (lo : 5001 < s.regs R.line) (mode : s.regs R.mode = 0) (lang : select s line ≠ 2)
    (bad : ¬ SysChars line) : Blocked B.row s := by
  have ne : line ≠ [] := by intro h; apply bad; simp [h,SysChars]
  obtain ⟨t,r⟩ := row ok endCh (.inl ne) data
  obtain ⟨u,body⟩ := routeBody r ord mode (fun e => False.elim (sysKind lang e)) rfl
  have bytes : At u.mem (u.regs R.line) line := by
    rw [body.linePtr]
    exact At_frame (At_append.mp data).1 fun a ha _ => body.stable.frame a (by omega)
  let v := setReg u R.p (u.regs R.line)
  have path : Run B.row s B.sys v := body.run.trans
    (.no (decide_eq_false (mt (body.kind.symm.trans ·) lang)) (.assign (.label .refl)))
  have fail := badSys (s := v) (body.linePtr.symm ▸ lo : 5001 < u.regs R.line) bytes
    (by change u.regs R.line + line.length = u.regs R.stop; rw [body.linePtr,body.stop]) bad
  exact fail.before path (body.stable.frame _ (by decide)) (body.stable.frame _ (by decide))

/-- Follow valid Sys rows to the first rejected byte, stopping strictly
before the declaration suffix. LF is whitespace, not an opcode. -/
theorem badWalk {body suffix : List Cells}
    (data : At s.mem (s.regs R.line) ([10].intercalate (body ++ suffix) ++ [0]))
    (ok : ∀ line ∈ body, Clean line) (ord : ∀ line ∈ body, ordinary line = true)
    (lo : 5001 < s.regs R.line) (root : s.regs R.root ≤ s.regs R.line) (mode : s.regs R.mode = 0)
    (lang : select s (body.headD []) ≠ 2) (bad : ¬ SysChars ([10].intercalate body)) :
    Blocked B.row s := by
  induction body generalizing s with
  | nil => exact False.elim (bad (by simp [SysChars]))
  | cons line body ih =>
    obtain ⟨clean,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨ord,rows⟩ := List.forall_mem_cons.mp ord
    change select s line ≠ 2 at lang
    rw [List.cons_append] at data
    by_cases good : SysChars line
    · have later : ¬ SysChars ([10].intercalate body) := fun h => bad (chars_cons.mpr ⟨good,h⟩)
      have more : body ++ suffix ≠ [] := by
        intro empty
        apply later
        simp [(List.append_eq_nil_iff.mp empty).1,SysChars]
      rw [List.intercalate_cons_of_ne_nil more,List.append_assoc,List.append_assoc,
        List.singleton_append] at data
      obtain ⟨u,path,frame,pos,kind,_,tail⟩ := advanceBody data clean ord lo mode
        (fun e => False.elim (sysKind lang e)) rfl (fun _ => good)
      have behind : u.regs R.root < u.regs R.line := by rw [frame.root,pos]; omega
      have fail := ih tail rest rows (by omega) (Nat.le_of_lt behind) (frame.mode.trans mode)
        (by rw [select,ite_eq_right (fun h => Nat.ne_of_lt behind h.1.symm),kind]; exact lang) later
      exact fail.before path (frame.frame _ (by decide)) (frame.frame _ (by decide))
    obtain ⟨sep,endCh,bytes⟩ := firstData data
    exact badBody clean ord endCh bytes lo mode lang good

end FormLang.Stage2.ModuleGuest.Root
