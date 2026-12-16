import FormLang.Stage2.LogicFormulaGuestFrame

/-!
# Resolved formula-reader paths

The `Run`s here are over the shipped commands, including the diagnostic
stores. A not-rejected prefix may still be followed by arbitrary later
checking, subject to the machine's actual control flow.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Tactics

abbrev sp (s : St) := s.regs R.stack
abbrev top (s : St) := s.mem (sp s)
abbrev look (s : St) := s.mem (s.regs R.tok + 1)
abbrev scan (s : St) := shift (setReg s R.name (word s))
abbrev named (s : St) := setReg (scan s) R.key (key s)

abbrev push (s : St) (k : Nat) := store (setReg s R.stack (sp s + 2)) (sp s + 2) k
abbrev bindName (s : St) := setReg (setReg s R.binder (word s)) R.tok (s.regs R.tok + 2)
abbrev pushRight (s : St) (k : Nat) :=
  shift (store (push (setReg s R.tag k) k) (sp s + 3) (s.regs R.node))
abbrev tagged (s : St) := setReg s R.tag (top s)
abbrev pop (s : St) := setReg (tagged s) R.stack (sp s - 2)

abbrev request (s : St) (a b ret : Nat) := setReg (setReg (setReg s R.a a) R.b b) R.ret ret
abbrev atomReq (s : St) := request (setReg s R.tag 0) (s.regs R.name) 0 1
abbrev predReq (s : St) :=
  request (setReg (setReg s R.tok (s.regs R.tok + 3)) R.tag 4) (s.regs R.node) 0 0
abbrev allReq (s : St) := request (setReg (pop s) R.binder 0) (s.regs R.node) 0 0
abbrev joinReq (s : St) := request (pop s) (s.mem (sp s - 2 + 3)) (s.regs R.node) 0

variable {s : St}

private theorem missing (pending : Pending s) : Rejected B.missing_close s :=
  ⟨store s 524286 2,.store (.jump .refl),by change 2 ≠ 0; decide,pending.2⟩

private theorem nested (pending : Pending s) : Rejected B.bad_binder s :=
  ⟨store s 524286 5,.store (.jump .refl),by change 5 ≠ 0; decide,pending.2⟩

private theorem unbound (pending : Pending s) : Rejected B.unbound s :=
  ⟨store s 524286 6,.store (.jump .refl),by change 6 ≠ 0; decide,pending.2⟩

theorem depth_guard (pending : Pending s) (ok : ¬Rejected B.formula s) : sp s ≤ 6256 :=
  Nat.le_of_not_gt fun deep => ok (.stop pending (.yes (decide_eq_true deep) .refl))

theorem name_guard (pending : Pending s) (ok : ¬Rejected B.formula s) (ne : word s ≠ 40) :
    3000000 ≤ word s := by
  have depth := depth_guard pending ok
  exact Nat.le_of_not_gt fun bad => ok (.stop (t := scan s) pending
    (.no (decide_eq_false (Nat.not_lt.mpr depth)) (.assign (.assign
      (.no (decide_eq_false ne) (.yes (decide_eq_true bad) .refl))))))

theorem parens_run (depth : sp s ≤ 6256) (left : word s = 40) :
    Run B.formula s B.formula (push (scan s) 4) :=
  .no (decide_eq_false (Nat.not_lt.mpr depth)) (.assign (.assign
    (.yes (decide_eq_true left) (.assign (.store (.jump .refl))))))

private theorem named_run (depth : sp s ≤ 6256) (name : 3000000 ≤ word s) :
    Run B.formula s (B.formula.drop 6) (named s) :=
  .no (decide_eq_false (Nat.not_lt.mpr depth)) (.assign (.assign
    (.no (decide_eq_false (show word s ≠ 40 by omega))
      (.no (decide_eq_false (Nat.not_lt.mpr name)) (.assign .refl)))))

theorem forall_run (depth : sp s ≤ 6256) (name : 3000000 ≤ word s)
    (all : key s = 3534730327660) : Run B.formula s B.forall_binder (named s) :=
  (named_run depth name).trans (.yes (decide_eq_true all) .refl)

theorem holds_run (depth : sp s ≤ 6256) (name : 3000000 ≤ word s)
    (holds : key s = 19561919091) (bracket : look s = 91) : Run B.formula s B.holds (named s) :=
  (named_run depth name).trans (.no (decide_eq_false (show key s ≠ 3534730327660 by omega))
    (.no (decide_eq_false (fun ne => ne holds)) (.yes (decide_eq_true bracket) .refl)))

theorem atom_run (depth : sp s ≤ 6256) (name : 3000000 ≤ word s)
    (ordinary : key s ≠ 3534730327660) (notList : key s ≠ 19561919091 ∨ look s ≠ 91) :
    Run B.formula s B.intern (atomReq (named s)) := by
  have leaf : Run B.atom (named s) B.intern (atomReq (named s)) :=
    .assign (.assign (.assign (.assign (.jump .refl))))
  refine (named_run depth name).trans (.no (decide_eq_false ordinary) ?_)
  by_cases isHolds : key s = 19561919091
  · exact .no (decide_eq_false (fun ne => ne isHolds)) (.no
      (decide_eq_false (notList.resolve_left (fun ne => ne isHolds))) (.label leaf))
  · exact .yes (decide_eq_true isHolds) leaf

theorem binder_guards (pending : Pending s) (ok : ¬Rejected B.forall_binder s) :
    s.regs R.binder = 0 ∧ 3000000 ≤ word s ∧ look s = 46 := by
  by_cases free : s.regs R.binder = 0
  · have pre : Run B.forall_binder s (B.forall_binder.drop 2) (setReg s R.binder (word s)) :=
      .no (decide_eq_false (fun ne => ne free)) (.assign .refl)
    have live := noReject ok pre
    by_cases name : word s < 3000000
    · exact False.elim (live ((nested (s := setReg s R.binder (word s)) pending).before
        (.yes (decide_eq_true name) .refl)))
    refine ⟨free,Nat.le_of_not_gt name,?_⟩
    by_cases dot : look s = 46
    · exact dot
    exact False.elim (live (.stop (t := setReg s R.binder (word s)) pending (.no (decide_eq_false name)
      (.yes (decide_eq_true dot) .refl))))
  · exact False.elim (ok ((nested pending).before (.yes (decide_eq_true free) .refl)))

theorem binder_run (free : s.regs R.binder = 0) (name : 3000000 ≤ word s) (dot : look s = 46) :
    Run B.forall_binder s B.formula (push (bindName s) 3) :=
  .no (decide_eq_false (fun ne => ne free)) (.assign
    (.no (decide_eq_false (Nat.not_lt.mpr name)) (.no (decide_eq_false (fun ne => ne dot))
      (.assign (.assign (.store (.jump .refl)))))))

theorem pred_guards (pending : Pending s) (ok : ¬Rejected B.atom_done s) (br : word s = 91) :
    s.regs R.binder ≠ 0 ∧ look s = s.regs R.binder ∧ s.mem (s.regs R.tok + 2) = 93 := by
  have live : ¬Rejected (B.atom_done.drop 1) s :=
    noReject ok (.no (decide_eq_false (fun ne => ne br)) .refl)
  have bad := unbound pending
  by_cases zero : s.regs R.binder = 0
  · exact False.elim (live (bad.before (.yes (decide_eq_true zero) .refl)))
  by_cases eq : look s = s.regs R.binder
  · refine ⟨zero,eq,?_⟩
    by_cases close : s.mem (s.regs R.tok + 2) = 93
    · exact close
    exact False.elim (live (bad.before (.no (decide_eq_false zero)
      (.no (decide_eq_false (fun ne => ne eq)) (.yes (decide_eq_true close) .refl)))))
  · exact False.elim (live (bad.before (.no (decide_eq_false zero) (.yes (decide_eq_true eq) .refl))))

theorem plain_run (nobr : word s ≠ 91) : Run B.atom_done s B.suffix s :=
  .yes (decide_eq_true nobr) .refl

theorem pred_run (br : word s = 91) (live : s.regs R.binder ≠ 0)
    (eq : look s = s.regs R.binder) (close : s.mem (s.regs R.tok + 2) = 93) :
    Run B.atom_done s B.intern (predReq s) :=
  .no (decide_eq_false (fun ne => ne br)) (.no (decide_eq_false live)
    (.no (decide_eq_false (fun ne => ne eq)) (.no (decide_eq_false (fun ne => ne close))
      (.assign (.assign (.assign (.assign (.jump (connective_run _)))))))))

theorem return_run (noAmp : word s ≠ 38) (done : word s ≠ 45 ∨ top s = 2) :
    Run B.suffix s B.returned s := by
  refine .no (decide_eq_false noAmp) ?_
  by_cases arrow : word s = 45
  · exact .no (decide_eq_false (fun ne => ne arrow))
      (.yes (decide_eq_true (done.resolve_left (fun ne => ne arrow))) .refl)
  exact .yes (decide_eq_true arrow) .refl

theorem conj_run (amp : word s = 38) : Run B.suffix s B.formula (pushRight s 2) :=
  .yes (decide_eq_true amp) (.assign (.label
    (.assign (.store (.store (.assign (.jump .refl)))))))

theorem imp_run (arrow : word s = 45) (loose : top s ≠ 2) :
    Run B.suffix s B.formula (pushRight s 1) :=
  .no (decide_eq_false (show word s ≠ 38 by omega)) (.no (decide_eq_false (fun ne => ne arrow))
    (.no (decide_eq_false loose) (.assign (.jump
      (.assign (.store (.store (.assign (.jump .refl)))))))))

theorem root_run (bottom : top s = 0) : Run B.returned s B.root (tagged s) :=
  .assign (.yes (decide_eq_true bottom) .refl)

private theorem pop_run (nonempty : top s ≠ 0) : Run B.returned s (B.returned.drop 3) (pop s) :=
  .assign (.no (decide_eq_false nonempty) (.assign .refl))

theorem close_run (pending : Pending s) (ok : ¬Rejected B.returned s) (parens : top s = 4) :
    word s = 41 ∧ Run B.returned s B.suffix (shift (pop s)) := by
  have path : Run B.returned s B.close (pop s) :=
    (pop_run (by omega : top s ≠ 0)).trans (.yes (decide_eq_true parens) .refl)
  by_cases eq : word s = 41
  · exact ⟨eq,path.trans (.no (decide_eq_false (fun ne => ne eq)) (.assign (.jump .refl)))⟩
  exact False.elim ((noReject ok path) ((missing (s := pop s) pending).before
    (.yes (decide_eq_true eq) .refl)))

theorem quantify_run (binder : top s = 3) : Run B.returned s B.intern (allReq s) :=
  (pop_run (by omega : top s ≠ 0)).trans (.no (decide_eq_false (show top s ≠ 4 by omega))
    (.yes (decide_eq_true binder) (.assign (.assign (.assign (.label (connective_run _)))))))

theorem join_run (op : top s = 1 ∨ top s = 2) : Run B.returned s B.intern (joinReq s) :=
  (pop_run (by omega : top s ≠ 0)).trans (.no (decide_eq_false (show top s ≠ 4 by omega))
    (.no (decide_eq_false (show top s ≠ 3 by omega))
      (.assign (.assign (.jump (connective_run _))))))

end FormLang.Stage2.LogicParserGuest.Climb
