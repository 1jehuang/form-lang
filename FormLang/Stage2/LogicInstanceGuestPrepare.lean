import FormLang.Stage2.LogicInstanceGuestState

/-! The first scan overwrites radix roots, erases atom keys and clears
exactly the rows needed for the product of node and index counts. -/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

private structure Scan (d : Plan) (s : St) (pc : Nat) : Prop extends Header d s where
  cursor : s.regs R.pc = pc
  ptr : s.regs R.p = d.start pc
  out : s.regs R.out = d.stop
  rows : ∀ {p}, d.RowAt p → fields s.mem p =
    if p < pc then erased d p else fields d.src.mem p
  map : ∀ {p}, d.RowAt p → p < pc → s.mem (5000000+p) = d.start p

variable {d : Plan} {s t : St} {pc p : Nat}

private def beginScan (s : St) :=
  setReg (setReg (setReg (store s 1048577 (s.regs R.node)) R.q (s.regs R.out))
    R.pc (s.mem 5002)) R.p 10000

private theorem parsed (d : Plan) : Run B.parsed d.src B.prepare (beginScan d.src) ∧
    Scan d (beginScan d.src) d.first := by
  refine ⟨.store (.assign (.assign (.assign (.label .refl)))),
    ⟨⟨d.pending,rfl,rfl,rfl,rfl,rfl,fun j lo _ => ite_eq_right (by omega)⟩,
      rfl,d.first_start.symm,rfl,?_,?_⟩⟩
  · intro p row
    have lo : d.first ≤ p := row.1
    have := d.bounds
    rw [ite_eq_right (by omega)]
    exact fields_eq fun i a _ => ite_eq_right (by omega)
  · intro p row lt
    exact False.elim (Nat.not_lt.mpr row.1 lt)

private def one (s : St) (pc : Nat) :=
  let m := Isa.upd s.mem (5000000+pc) (s.regs R.p)
  let m := if s.mem (pc+524288) = 0 then Isa.upd m (pc+524289) 0 else m
  setReg (setReg {s with mem := m} R.p (s.regs R.p + s.regs R.indices)) R.pc (pc+3)

private abbrev test := B.prepared.drop 1

private theorem prepare_run (cur : s.regs R.pc = pc) : Run B.prepare s test (one s pc) := by
  subst pc
  have tag : Isa.upd s.mem (5000000+s.regs R.pc) (s.regs R.p) (s.regs R.pc+524288) =
      s.mem (s.regs R.pc+524288) := ite_eq_right (by omega)
  unfold one
  dsimp only
  split
  · rename_i eq
    exact .store (.assign (.no (decide_eq_false (fun ne => ne (tag.trans eq)))
      (.store (.label (.assign .refl)))))
  · rename_i ne
    exact .store (.assign (.yes (decide_eq_true (fun eq => ne (tag.symm.trans eq)))
      (.assign .refl)))

private theorem one_other (j : Nat) (ne : j ≠ 5000000+pc) (ne' : j ≠ pc+524289) :
    (one s pc).mem j = s.mem j := by
  unfold one
  dsimp only [setReg]
  split
  · exact (ite_eq_right ne').trans (ite_eq_right ne)
  · exact ite_eq_right ne

private theorem one_map (s : St) (pc : Nat) : (one s pc).mem (5000000+pc) = s.regs R.p := by
  unfold one
  dsimp only [setReg]
  split
  · exact (ite_eq_right (show 5000000+pc ≠ pc+524289 by omega)).trans (ite_eq_left rfl)
  · exact ite_eq_left rfl

private theorem one_row (row : fields s.mem pc = fields d.src.mem pc) :
    fields (one s pc).mem pc = erased d pc := by
  have a := one_other (s := s) (pc := pc) (pc+524288) (by omega) (by omega)
  have b := one_other (s := s) (pc := pc) (pc+524290) (by omega) (by omega)
  have c : (one s pc).mem (pc+524289) =
      if s.mem (pc+524288) = 0 then 0 else s.mem (pc+524289) := by
    unfold one
    dsimp only [setReg]
    split
    · exact ite_eq_left rfl
    · exact ite_eq_right (by omega)
  simp only [fields,Prod.mk.injEq] at row
  rw [fields,a,c,b,row.1,row.2.1,row.2.2]; rfl

private theorem Scan.next (h : Scan d s pc) (row : d.RowAt pc) : Scan d (one s pc) (pc+3) := by
  have lo : d.first ≤ pc := row.1
  have hi : pc+3 ≤ d.stop := row.2.1
  have := d.bounds
  refine ⟨h.toHeader.frame rfl rfl (fun j zone => one_other j (by omega) (by omega)),
    rfl,?_,h.out,?_,?_⟩
  · change s.regs R.p + s.regs R.indices = _
    rw [h.ptr,h.width,Plan.step row]
  · intro p rp
    have upper : p+3 ≤ d.stop := rp.2.1
    rcases Nat.lt_trichotomy p pc with lt | rfl | gt
    · have := Plan.apart rp row lt
      rw [fields_eq (m := s.mem) (fun i a b => one_other i (by omega) (by omega)),
        h.rows rp,ite_eq_left lt,ite_eq_left (by omega)]
    · rw [ite_eq_left (by omega)]
      exact one_row ((h.rows rp).trans (ite_eq_right (Nat.lt_irrefl _)))
    · have := Plan.apart row rp gt
      rw [fields_eq (m := s.mem) (fun i a b => one_other i (by omega) (by omega)),
        h.rows rp,ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro p rp lt
    by_cases eq : p = pc
    · subst p; exact (one_map s pc).trans h.ptr
    have : p < pc := by
      by_cases bad : p < pc
      · exact bad
      have := Plan.apart row rp (by omega)
      omega
    exact (one_other _ (by omega) (by omega)).trans (h.map rp this)

private theorem Scan.done (h : Scan d s pc) (row : d.RowAt pc) :
    ∃ t, Run B.prepare s B.clear t ∧ Scan d t d.stop ∧ t.regs R.start = 10000 := by
  generalize fuel : d.stop - pc = n
  induction n using Nat.strongRecOn generalizing pc s with
  | ind n ih =>
    have next := h.next row
    have run := prepare_run h.cursor
    have le : pc+3 ≤ d.stop := row.2.1
    by_cases more : pc+3 < d.stop
    · have again : Run test (one s pc) B.prepare (one s pc) :=
        .yes (decide_eq_true (show (one s pc).regs R.pc < (one s pc).regs R.q by
          rw [next.cursor,next.q]; exact more)) .refl
      have nextRow : d.RowAt (pc+3) := by
        have mod : pc % 3 = d.first % 3 := row.2.2
        have := d.aligned
        exact ⟨Nat.le_trans row.1 (by omega),show pc+3+3 ≤ d.stop by omega,
          show (pc+3) % 3 = d.first % 3 by omega⟩
      obtain ⟨t,path,endScan,init⟩ := ih (d.stop - (pc+3)) (by omega) next nextRow rfl
      exact ⟨t,(run.trans again).trans path,endScan,init⟩
    · have eq : d.stop = pc+3 := by omega
      have last : ¬(one s pc).regs R.pc < (one s pc).regs R.q := by
        rw [next.cursor,next.q]; exact more
      refine ⟨setReg (one s pc) R.start 10000, run.trans
        (.no (decide_eq_false last) (.assign (.label .refl))),?_,rfl⟩
      rw [eq]
      exact ⟨next.toHeader.frame rfl rfl (fun _ _ => rfl),next.cursor,next.ptr,
        next.out,next.rows,next.map⟩

private def clearOne (s : St) :=
  setReg (store s (s.regs R.start) 0) R.start (s.regs R.start+1)

private theorem clear_run (le : s.regs R.start ≤ s.regs R.p) :
    ∃ t, Run B.clear s B.universals t ∧ (∀ r, r ≠ R.start → t.regs r = s.regs r) ∧
      (∀ i, s.regs R.start ≤ i → i < s.regs R.p → t.mem i = 0) ∧
      (∀ i, i < s.regs R.start ∨ s.regs R.p ≤ i → t.mem i = s.mem i) := by
  generalize fuel : s.regs R.p - s.regs R.start = n
  induction n generalizing s with
  | zero =>
    have eq : s.regs R.start = s.regs R.p := by omega
    exact ⟨s,.yes (decide_eq_true eq) .refl,fun _ _ => rfl,
      fun i lo hi => False.elim (by omega),fun _ _ => rfl⟩
  | succ n ih =>
    have ne : s.regs R.start ≠ s.regs R.p := by omega
    have path : Run B.clear s B.clear (clearOne s) :=
      .no (decide_eq_false ne) (.store (.assign (.jump .refl)))
    have pc : (clearOne s).regs R.p = s.regs R.p := rfl
    have start : (clearOne s).regs R.start = s.regs R.start + 1 := rfl
    obtain ⟨t,run,regs,zero,same⟩ := ih (s := clearOne s) (by omega) (by omega)
    refine ⟨t,path.trans run,fun r hr => (regs r hr).trans (ite_eq_right hr),?_,?_⟩
    · intro i lo hi
      by_cases eq : i = s.regs R.start
      · exact (same i (by omega)).trans (ite_eq_left eq)
      exact zero i (by omega) (by omega)
    · intro i outside
      exact (same i (by omega)).trans (ite_eq_right (by omega))

/-- Construct all maps and zero sentinels without assuming that any scratch
word was clear. This also covers `indices = 0` (no cache stores). -/
theorem prepare (d : Plan) : ∃ t, Run B.parsed d.src B.universals t ∧
    State d t ∧ t.regs R.out = d.stop ∧
    ∀ p i, d.RowAt p → i < d.width → t.mem (d.slot p i) = 0 := by
  obtain ⟨begin,scan⟩ := parsed d
  obtain ⟨s,run,h,start⟩ := scan.done ⟨Nat.le_refl _,d.bounds.2.1,rfl⟩
  have ptr := h.ptr
  have low : 10000 ≤ d.start d.stop := Nat.le_add_right _ _
  obtain ⟨t,clear,regs,zero,same⟩ := clear_run (s := s) (by omega)
  have out := (regs _ (show R.out ≠ R.start by decide)).trans h.out
  have empty (p i) (row : d.RowAt p) (hi : i < d.width) : t.mem (d.slot p i) = 0 := by
    have := Plan.slot_bounds row hi
    exact zero _ (by omega) (by omega)
  have := d.end_start
  have := d.bounds
  refine ⟨t,(begin.trans run).trans clear,⟨h.toHeader.frame (regs _ (by decide))
    (regs _ (by decide)) (fun j zone => same _ (by omega)), Nat.le_of_eq out.symm,
    by omega,by rw [out,d.aligned],?_,?_,fun i lo hi => False.elim (by omega),?_⟩,out,empty⟩
  · intro p row
    have hi : p+3 ≤ d.stop := row.2.1
    rw [fields_eq (m := s.mem) (fun j lo hi => same _ (by omega)), h.rows row,ite_eq_left (by omega)]
  · intro p row
    have hi : p+3 ≤ d.stop := row.2.1
    exact (same _ (by omega)).trans (h.map row (by omega))
  · intro p i b seen hi live
    exact False.elim (live (empty p i seen.row hi))

end FormLang.Stage2.LogicParserGuest.Instances
