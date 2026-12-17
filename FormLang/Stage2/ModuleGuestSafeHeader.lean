import FormLang.Stage2.ModuleGuestSafeRule

/-! A complete name lookup is needed before testing or setting its mark.
The saved identifier endpoints and row credits then suffice for all three
kinds of job, independently of whether the name denotes a valid theorem. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {r : Row} {src s : St}

private theorem fresh (ok : OK r (s.regs R.p) s) (node : Node (s.regs R.heap) (s.regs R.node))
    (lo : r.line ≤ s.regs R.start) (word : s.regs R.start < s.regs R.link)
    (left : s.regs R.link ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (names : s.regs R.names ≤ 2100000 + (r.line-r.base))
    (terms : s.regs R.terms ≤ 2900000 + (r.line-r.base))
    (count : s.mem 524285 ≤ r.line-r.base) (tail : Next r) : Guard B.fresh s := by
  have := ok.limit (Nat.le_of_lt hi)
  have := node.2.1
  have := node.1
  let m := Isa.upd (Isa.upd (Isa.upd s.mem (s.regs R.node+3) 1) 5003 (s.regs R.start))
    5004 (s.regs R.link)
  have old : m 524285 ≤ r.line-r.base := by
    change Isa.upd s.mem (s.regs R.node+3) 1 524285 ≤ _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact count
  have frame := ((ok.mark (Nat.le_of_lt hi) node).scratch (i := 5003) (v := s.regs R.start)
    (by decide)).scratch (i := 5004) (v := s.regs R.link) (by decide)
  have small : m 524285 < 786435 := frame.room.2.2
  have live : r.line ≤ s.regs R.p := by omega
  have stop : s.regs R.link ≤ r.stop := by omega
  refine .assign trivial (.either (by mod_bounds) .duplicate (.store (by mod_bounds)
    (.store (by mod_bounds) (.store (by mod_bounds) (.store ?_ ?_)))))
  · refine ⟨trivial,⟨⟨trivial,by change 524285 < LinuxSeed.guestWords; decide⟩,trivial,?_⟩,
      by change 524285 < LinuxSeed.guestWords; decide⟩
    change m 524285 + 1 < 2^64
    omega
  · exact classify (frame.counted old) ⟨node,lo,word,stop,names,terms⟩ live hi tail

private theorem declaration_name (arg : src.regs R.arg = 0) (lo : r.line ≤ src.regs R.p)
    (paid : Credit r.base r.line (src.regs R.heap) (src.regs R.names) (src.regs R.terms)
      (src.mem 524285)) (tail : Next r) : Punctuation r src := by
  intro s found
  have off : s.regs R.arg = 0 := found.keep.arg.trans arg
  have := found.punct
  have := r.cap
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (fun ne => ne off)) (.either (by mod_bounds)
    .invalid (fresh found.frame found.node (Nat.le_trans lo found.beginAt) found.word
      found.endAt found.punct ?_ ?_ ?_ tail))
  · rw [found.keep.names]; exact paid.names.2
  · rw [found.keep.terms]; exact paid.terms.2
  · rw [found.keep.same _ (by unfold Outside; decide)]; exact paid.counted

private theorem declare (ok : OK r r.line s) (lo : r.line ≤ s.regs R.p)
    (paid : Credit r.base r.line (s.regs R.heap) (s.regs R.names) (s.regs R.terms)
      (s.mem 524285)) (tail : Next r) : Guard B.declare s :=
  .assign trivial (.label (name_space lo (ok.mono lo)
    (declaration_name (src := setReg s R.arg 0) rfl lo paid tail)))

theorem header (ok : OK r r.line s) (lo : r.line ≤ s.regs R.p)
    (paid : Credit r.base r.line (s.regs R.heap) (s.regs R.names) (s.regs R.terms)
      (s.mem 524285)) (tail : Next r) : Guard B.header s :=
  .assign trivial (.either ⟨trivial,trivial⟩ (declare ok lo paid tail)
    (.assign trivial (.label (declare ok lo paid tail))))

end FormLang.Stage2.ModuleGuest.Safety
