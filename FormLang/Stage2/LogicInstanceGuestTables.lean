import FormLang.Stage2.LogicInstanceGuestPacking

/-! Resolve each branch of `table`, including non-binder rows, and execute
all intermediate `table_entry` loops before exposing the `publish` cursor. -/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

variable {d : Plan} {core s t : St} {pc : Nat}

private def openTable (s : St) (pc : Nat) : St :=
  let m := Isa.upd (Isa.upd s.mem (pc+524289) (s.regs R.out)) (pc+524290) (s.regs R.indices)
  setReg (setReg {s with mem := m} R.p (s.mem (5000000 + ptr s pc))) R.n 0

private theorem open_other (j : Nat) (na : j ≠ pc+524289) (nb : j ≠ pc+524290) :
    (openTable s pc).mem j = s.mem j := (ite_eq_right nb).trans (ite_eq_right na)

private theorem open_row (s : St) (pc : Nat) :
    fields (openTable s pc).mem pc = (s.mem (pc+524288),s.regs R.out,s.regs R.indices) := by
  simp [fields,openTable,setReg]

private theorem open_run (cur : s.regs R.pc = pc) (ne : s.regs R.pc ≠ s.regs R.q)
    (tag : s.mem (pc+524288) = 3) : Run B.table s B.table_entry (openTable s pc) := by
  subst pc
  exact .no (decide_eq_false ne) (.no (decide_eq_false (fun bad => bad tag))
    (.assign (.store (.store (.assign (.label .refl))))))

private theorem Packing.open_ptr (h : Packing d core s pc) (row : d.RowAt pc) (tag : d.tag pc = 3) :
    (openTable s pc).regs R.p = d.start (d.left pc) ∧ d.start (d.left pc) + d.width ≤ 260000 := by
  obtain ⟨orig,b,seen⟩ := Plan.binder row tag
  have eq : ptr s pc = d.left pc :=
    (congrArg (fun x => x.2.1) (h.original row (.inl (Nat.le_refl _)))).trans
      (h.complete.read orig (by decide)).2.1
  have limit := Plan.mono (d := d) (show d.left pc+3 ≤ d.stop from seen.row.2.1)
  rw [Plan.step seen.row] at limit
  refine ⟨?_,Nat.le_trans limit d.end_start⟩
  change s.mem (5000000 + ptr s pc) = _
  rw [eq,h.scratch _ (.inr (by omega)),h.complete.map seen.row]

private theorem Packing.filled (h : Packing d core s pc) (row : d.RowAt pc) (tag : d.tag pc = 3)
    (e : Emitted (openTable s pc) t) : Batch d core s t pc := by
  have high : pc+3 ≤ d.stop := row.2.1
  have := h.complete.lower
  have := h.low
  have width : (openTable s pc).regs R.indices = d.width := h.width
  have zero : (openTable s pc).regs R.n = 0 := rfl
  have eq : (openTable s pc).regs R.out = s.regs R.out := rfl
  have count : t.regs R.out = s.regs R.out + d.width := by rw [e.out,width,zero,Nat.sub_zero,eq]
  have before : fields t.mem pc = (3,s.regs R.out,d.width) := by
    have atPc : s.mem (pc+524288) = 3 :=
      (congrArg Prod.fst (h.original row (.inl (Nat.le_refl _)))).trans ((h.complete.tag row).trans tag)
    rw [fields_eq (m := (openTable s pc).mem) (fun j lo hi => e.same j (.inl (by omega))),
      open_row,atPc,h.width]
  have base : ptr t pc = s.regs R.out := congrArg (fun x => x.2.1) before
  refine ⟨e.q,e.width,by omega,e.room,?_,fun ne => False.elim (ne tag),
    fun _ => ⟨count,base,by rw [base]; exact h.low,by rw [base,count]; exact Nat.le_refl _,
      congrArg Prod.fst before,congrArg (fun x => x.2.2) before,?_⟩⟩
  · intro j left right zone
    exact (e.same j zone).trans (open_other j left right)
  · intro i bound
    obtain ⟨ptr',lim⟩ := h.open_ptr row tag
    have hit := e.entries i (by omega)
    rw [eq,ptr',zero] at hit
    simp only [Nat.add_zero] at hit
    rw [base,hit,open_other _ (by omega) (by omega),h.scratch _ (.inl (by omega))]

private theorem Packing.one (h : Packing d core s pc) (cur : s.regs R.pc = pc)
    (row : d.RowAt pc) (pass : ¬Rejected B.table s) :
    ∃ t, Run B.table s B.next_table t ∧ Batch d core s t pc ∧ t.regs R.pc = pc := by
  have high : pc+3 ≤ d.stop := row.2.1
  have ne : s.regs R.pc ≠ s.regs R.q := by rw [cur,h.q]; omega
  have tag : s.mem (pc+524288) = d.tag pc :=
    (congrArg Prod.fst (h.original row (.inl (Nat.le_refl _)))).trans (h.complete.tag row)
  by_cases all : d.tag pc = 3
  · have path := open_run cur ne (tag.trans all)
    have pending : Pending (openTable s pc) :=
      ⟨(open_other _ (by omega) (by omega)).trans h.pending.1,
        (open_other _ (by omega) (by omega)).trans h.pending.2⟩
    obtain ⟨ptr',lim⟩ := h.open_ptr row all
    have idx : (openTable s pc).regs R.indices = d.width := h.width
    obtain ⟨t,tail,emitted⟩ := entries pending (by omega) (Nat.zero_le _) h.high (noReject pass path)
    exact ⟨t,path.trans tail,h.filled row all emitted,emitted.pc.trans cur⟩
  · have skip : s.mem (s.regs R.pc+524288) ≠ 3 := by rwa [cur,tag]
    exact ⟨s,.no (decide_eq_false ne) (.yes (decide_eq_true skip) .refl),
      ⟨rfl,rfl,Nat.le_refl _,h.high,fun _ _ _ _ => rfl,fun _ => ⟨rfl,rfl⟩,
        fun eq => False.elim (all eq)⟩,cur⟩

private theorem Packing.next (h : Packing d core s pc) (row : d.RowAt pc)
    (step : Batch d core s t pc) : Packing d core (setReg t R.pc (t.regs R.pc+3)) (pc+3) := by
  have post := h.advance row step
  exact ⟨post.toHeader.frame rfl rfl (fun _ _ => rfl),post.complete,post.low,post.high,
    post.scratch,post.original,post.copies,post.small,
    fun rp lt tag => by
      have x := post.done rp lt tag
      exact ⟨x.low,x.high,x.tag,x.count,x.entries⟩,post.ordered⟩

private theorem Packing.scan (h : Packing d core s pc) (cur : s.regs R.pc = pc)
    (cursor : pc = d.stop ∨ d.RowAt pc) (pass : ¬Rejected B.table s) :
    ∃ t, Run B.table s B.publish t ∧ Packing d core t d.stop := by
  generalize size : d.stop-pc = n
  induction n using Nat.strongRecOn generalizing s pc with
  | ind n ih =>
    rcases cursor with rfl | row
    · exact ⟨s,.yes (decide_eq_true (cur.trans h.q.symm)) .refl,h⟩
    obtain ⟨t,head,batch,pos⟩ := h.one cur row pass
    have jump : Run B.next_table t B.table (setReg t R.pc (t.regs R.pc+3)) := .assign (.jump .refl)
    have hi : pc+3 ≤ d.stop := row.2.1
    have path := head.trans jump
    obtain ⟨u,tail,done⟩ := ih (d.stop-(pc+3)) (by omega) (h.next row batch)
      (congrArg (·+3) pos) (Plan.next row) (noReject pass path) rfl
    exact ⟨u,path.trans tail,done⟩

theorem tables (full : Complete d s) (pass : ¬Rejected B.tables s) :
    ∃ t, Run B.tables s B.publish t ∧ Packing d s t d.stop := by
  have path : Run B.tables s B.table (setReg s R.pc (s.mem 5002)) := .assign (.label .refl)
  obtain ⟨t,tail,done⟩ := (Packing.start full).scan full.first
    (.inr ⟨Nat.le_refl _,d.bounds.2.1,rfl⟩) (noReject pass path)
  exact ⟨t,path.trans tail,done⟩

/-- The publication cursor is reached with the *initial* pending header,
not a success status inherited from a caller or an intermediate pass. -/
theorem beforePublish (d : Plan) : Rejected B.parsed d.src ∨
    ∃ core t, Run B.parsed d.src B.tables core ∧ Run B.tables core B.publish t ∧
      Packing d core t d.stop := by
  by_cases bad : Rejected B.parsed d.src
  · exact .inl bad
  obtain ⟨core,path,full⟩ := (allInstances d).resolve_left bad
  obtain ⟨t,tail,done⟩ := tables full (noReject bad path)
  exact .inr ⟨core,t,path,tail,done⟩

end FormLang.Stage2.LogicParserGuest.Instances
