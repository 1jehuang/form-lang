import FormLang.Stage2.TermGuestDirect

/-!
# Commit guard, global publication and optional sweep

Only the proposition check is bypassed on the definition path. Pointer
comparison and both global writes run before testing the heap watermark.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

variable {s : St} {w : World} {σ τ : TermKernel.State} {d pc stop fuel op arg : Nat}

private def loadedSort (s : St) := setReg s R.p (s.mem (s.regs R.sp-3))

private theorem before_compare (kind : TermKernel.Kind) (cmd : s.regs R.op = kind.opcode) :
    Rejected B.commit s ∨ s.regs R.ctx = 50000 ∧ s.regs R.sp = 100004 ∧
      s.regs R.globals < 16384 ∧ s.mem (s.mem 100001) = 0 ∧
      (kind = .thm → s.mem (s.mem 100001+1) = 0) ∧
      Run B.commit s B.compare (loadedSort s) := by
  by_cases ctx : s.regs R.ctx ≠ 50000
  · exact .inl ⟨s,.yes (decide_eq_true ctx) .refl,rfl⟩
  by_cases sp : s.regs R.sp ≠ 100004
  · exact .inl ⟨s,.no (decide_eq_false ctx) (.yes (decide_eq_true sp) .refl),rfl⟩
  by_cases cap : s.regs R.globals ≥ 16384
  · exact .inl ⟨s,.no (decide_eq_false ctx) (.no (decide_eq_false sp)
      (.yes (decide_eq_true cap) .refl)),rfl⟩
  have first : Run B.commit s (B.commit.drop 4) (loadedSort s) :=
    .no (decide_eq_false ctx) (.no (decide_eq_false sp) (.no (decide_eq_false cap) (.assign .refl)))
  let p := s.mem (s.regs R.sp-3)
  by_cases notSort : s.mem p ≠ 0
  · exact .inl ⟨_,first.trans (.yes (decide_eq_true notSort) .refl),rfl⟩
  have eq : p = s.mem 100001 := by unfold p; rw [show s.regs R.sp = 100004 by omega]
  have kindOK : s.mem (s.mem 100001) = 0 := by rw [← eq]; omega
  by_cases defn : s.regs R.op = 7
  · refine .inr ⟨by omega,by omega,by omega,kindOK,?_,
      first.trans (.no (decide_eq_false notSort) (.yes (decide_eq_true defn) .refl))⟩
    intro e; rw [e] at cmd
    change s.regs R.op = 8 at cmd; omega
  by_cases notProp : s.mem (p+1) ≠ 0
  · exact .inl ⟨_,first.trans (.no (decide_eq_false notSort) (.no (decide_eq_false defn)
      (.yes (decide_eq_true notProp) .refl))),rfl⟩
  refine .inr ⟨by omega,by omega,by omega,kindOK,?_,
    first.trans (.no (decide_eq_false notSort) (.no (decide_eq_false defn)
      (.no (decide_eq_false notProp) (.label .refl))))⟩
  intro _; rw [← eq]; omega

theorem Active.commit_run (h : Active s w σ d) (kind : TermKernel.Kind)
    (cmd : s.regs R.op = kind.opcode) (zero : s.regs R.arg = 0) : Worked B.commit s w := by
  rcases before_compare kind cmd with bad|⟨ctx,sp,cap,sort,prop,start⟩
  · exact .inl bad
  by_cases ne : s.mem (s.regs R.sp-4) ≠ s.mem (s.regs R.sp-1)
  · exact .inl ⟨_,start.trans (.yes (decide_eq_true ne) .refl),rfl⟩
  let g := s.regs R.globals
  let p := 10000+g+g
  let a := store (setReg (loadedSort s) R.p p) p (s.mem (s.regs R.sp-2))
  let t := setReg (setReg (store a (p+1) (a.mem (s.regs R.sp-4))) R.globals (g+1))
    R.sp (s.regs R.floor)
  have keep : a.mem (s.regs R.sp-4) = s.mem (s.regs R.sp-4) :=
    ite_eq_right (by unfold p g; omega)
  refine .inr (.inr ⟨t,commitWords w g,(bank s).committed,0,?_,?_,Nat.zero_le _,
    ⟨⟨?_,h.heap,h.slots⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.k⟩⟩)
  · have high : ¬ s.regs R.op < 7 := by rw [cmd]; cases kind <;> decide
    rw [afterOp,ite_eq_right high]
    exact start.trans (.no (decide_eq_false ne)
      (.assign (.store (.store (.assign (.assign .refl))))))
  · rw [cmd,zero]
    refine .commit ctx sp cap ?_ ?_ ?_
    · rw [← h.mem]; exact sort
    · rw [← h.mem]; exact prop
    · rw [← h.mem]; rw [sp] at ne
      change ¬ s.mem 100000 ≠ s.mem 100003 at ne; omega
  · change Isa.upd (Isa.upd s.mem p (s.mem (s.regs R.sp-2))) (p+1)
      (a.mem (s.regs R.sp-4)) = _
    rw [keep,sp,h.mem]; rfl

private theorem commit_shape {r q : Regs} {u : World} {c : Nat}
    (action : Action u r op arg w q c) (large : 7 ≤ op)
    (ok : TermKernel.step d σ op arg = some τ) :
    ∃ ds, τ = ⟨ds,[],[]⟩ ∧ 0 < ds.length := by
  obtain ⟨kind,rfl,rfl⟩ : ∃ k : TermKernel.Kind, op = k.opcode ∧ arg = 0 := by
    cases action <;> first | omega | exact ⟨_,rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := TermKernel.commit_iff.mp ok
  exact ⟨_,rfl,by simp⟩

/-- Turn the independent pre-clear sweep result into a real `read` state.
The low roots and positive heap are consequences of the committing step. -/
private theorem after_sweep (sweep : SweepCut) {ds : List TermKernel.Decl}
    (h : AtRead s w (regs ⟨ds,[],[]⟩) pc stop fuel) (layout : Layout w ⟨ds,[],[]⟩ d)
    (pos : 0 < ds.length) (large : 7 ≤ op) (high : w.mem 9902 ≤ addr w.len) (more : pc ≠ stop) :
    Rejected B.sweep s ∨ ∃ t u left, Run B.sweep s B.read t ∧
      Boundary w ds.length op pc stop fuel u left ∧ AtRead t u (regs ⟨ds,[],[]⟩) pc stop left := by
  rcases sweep h.toLoaded layout pos h.globals with bad|⟨o,t,done,run,keep,mem,heap,slots,charge⟩
  · exact .inl bad
  rw [h.fuel] at done
  have reset := (layout.reset pos done).collected
  refine .inr ⟨_,_,_,run.trans (cold_run t),.sweep large high more done,
    ⟨⟨mem,?_,?_⟩,keep.globals.trans h.globals,keep.ctx.trans h.ctx,keep.floor.trans h.floor,
      keep.sp.trans h.sp,keep.pc.trans h.pc,keep.stop.trans h.stop,charge,keep.k.trans h.k⟩⟩
  · change t.regs R.heap = addr (TermCompact.count o.heap)
    rw [heap,reset.heap,TermCompact.count_addr]
  · change t.regs R.slots = min (TermCompact.count o.heap) 25000
    rw [slots,reset.slots,reset.heap,TermCompact.count_addr]

theorem boundary_run (sweep : SweepCut) {r q : Regs} {u : World} {c : Nat}
    (h : AtRead s w (regs τ) pc stop fuel) (layout : Layout w τ d)
    (action : Action u r op arg w q c) (ok : TermKernel.step d σ op arg = some τ) :
    Rejected (afterOp op) s ∨ ∃ t v left, Run (afterOp op) s B.read t ∧
      Boundary w τ.globals.length op pc stop fuel v left ∧ AtRead t v (regs τ) pc stop left := by
  unfold afterOp
  split
  · rename_i low; exact .inr ⟨_,_,_,.refl,.skip (.inl low),h⟩
  rename_i ge
  by_cases low : s.regs R.heap < s.mem 9902
  · rw [h.heap,h.mem] at low
    refine .inr ⟨_,_,_,.yes ?_ .refl,.skip (.inr (.inl low)),h⟩
    rw [← h.heap,← h.mem] at low; exact decide_eq_true low
  by_cases last : s.regs R.pc = s.regs R.endPC
  · exact .inr ⟨_,_,_,.no (decide_eq_false low) (.yes (decide_eq_true last) .refl),
      .skip (.inr (.inr (h.pc.symm.trans (last.trans h.stop)))),h⟩
  have start : Run B.boundary s B.sweep s := .no (decide_eq_false low) (.no (decide_eq_false last) .refl)
  rw [h.heap,h.mem] at low
  rw [h.pc,h.stop] at last
  obtain ⟨ds,rfl,pos⟩ := commit_shape action (Nat.le_of_not_lt ge) ok
  rcases after_sweep sweep h layout pos (Nat.le_of_not_lt ge) (Nat.le_of_not_lt low) last with
    ⟨_,bad,g⟩|⟨_,_,_,run,rest⟩
  · exact .inl ⟨_,start.trans bad,g⟩
  · exact .inr ⟨_,_,_,start.trans run,rest⟩

end FormLang.Stage2.TermGuest
