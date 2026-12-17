import FormLang.Stage2.SimdGuestPacket

/-! Execute both startup loops by induction on the unfilled part of each
table. The fields use distinct strides and neither the old register values
nor any of the five old tables are inputs to the resulting contents. -/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

variable {p : List Row} {raw : List Nat} {s t : St} {m m' : Nat → Nat} {i : Nat}

private theorem Setup.keep (ready : Setup p raw s) (h : Input p raw)
    (mem : ∀ a < 8950000, t.mem a = s.mem a)
    (regs : ∀ r, r ≠ R.i → r ≠ R.val → r ≠ R.j → r ≠ R.k → t.regs r = s.regs r) :
    Setup p raw t := by
  have room := h.space
  unfold tableBase bodyBase imageBase at room
  refine ⟨⟨?_,?_,?_,?_⟩,(mem _ (by decide)).trans ready.status,?_,?_,?_,?_,?_,?_⟩
  · exact At_frame ready.packet.plans fun a _ hi => mem _ (by omega)
  · apply At_frame ready.packet.isa
    intro a _ hi; unfold imageBase at hi; exact mem _ (by omega)
  · apply At_frame ready.packet.payload
    intro a _ hi; unfold bodyBase imageBase at hi; exact mem _ (by omega)
  · apply At_frame ready.packet.entries
    intro a _ hi; unfold tableBase bodyBase imageBase at hi; exact mem _ (by omega)
  all_goals rw [regs _ (by decide) (by decide) (by decide) (by decide)]
  · exact ready.plan
  · exact ready.image
  · exact ready.body
  · exact ready.stop
  · exact ready.table
  · exact ready.n

private structure VectorFields (m : Nat → Nat) (i : Nat) : Prop where
  vd : ∀ j < i, m (8950000 + j) = 256 * j
  vs2 : ∀ j < i, m (8950100 + j) = 2097152 * j
  vs1 : ∀ j < i, m (8950200 + j) = 65536 * j

private theorem VectorFields.keep (v : VectorFields m 16)
    (mem : ∀ a < 8950300, m' a = m a) : VectorFields m' 16 := by
  refine ⟨?_,?_,?_⟩
  · intro j hj; rw [mem _ (by omega),v.vd _ hj]
  · intro j hj; rw [mem _ (by omega),v.vs2 _ hj]
  · intro j hj; rw [mem _ (by omega),v.vs1 _ hj]

private def fieldStep (s : St) :=
  let m := store s (8950000 + s.regs R.i) (s.regs R.val)
  let m := store m (8950100 + s.regs R.i) (s.regs R.j)
  let m := store m (8950200 + s.regs R.i) (s.regs R.k)
  let t := setReg m R.i (s.regs R.i + 1)
  let t := setReg t R.val (s.regs R.val + 256)
  let t := setReg t R.j (s.regs R.j + 2097152)
  setReg t R.k (s.regs R.k + 65536)

private theorem field_grow (hi : i < 16) (v : VectorFields s.mem i)
    (idx : s.regs R.i = i) (a : s.regs R.val = 256 * i)
    (b : s.regs R.j = 2097152 * i) (c : s.regs R.k = 65536 * i) :
    VectorFields (fieldStep s).mem (i+1) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro j hj
    simp only [fieldStep, setReg, store, Isa.upd, idx, a, b, c]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · repeat' first | rfl | omega | split
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      first | exact v.vd _ lt | exact v.vs2 _ lt | exact v.vs1 _ lt

private theorem field_loop {s : St} {i : Nat} (h : Input p raw) (ready : Setup p raw s)
    (hi : i < 16) (v : VectorFields s.mem i) (idx : s.regs R.i = i)
    (a : s.regs R.val = 256 * i) (b : s.regs R.j = 2097152 * i) (c : s.regs R.k = 65536 * i) :
    ∃ t, Run B.fields s B.homes t ∧ LowFrame s.mem t.mem ∧ Setup p raw t ∧ VectorFields t.mem 16 := by
  have mem : ∀ k < 8950000, (fieldStep s).mem k = s.mem k := by
    intro k hk
    simp only [fieldStep, setReg, store, Isa.upd]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  have frame : LowFrame s.mem (fieldStep s).mem := fun k hk _ => mem k (by omega)
  have keep : Setup p raw (fieldStep s) := ready.keep h mem (by
    intro r wi wv wj wk; simp [fieldStep, setReg, store, wi, wv, wj, wk])
  have more := field_grow hi v idx a b c
  have j : (fieldStep s).regs R.i = i + 1 := congrArg (· + 1) idx
  by_cases step : i+1 < 16
  · have va : (fieldStep s).regs R.val = 256 * (i+1) := by
      change s.regs R.val + 256 = _; omega
    have vb : (fieldStep s).regs R.j = 2097152 * (i+1) := by
      change s.regs R.j + 2097152 = _; omega
    have vc : (fieldStep s).regs R.k = 65536 * (i+1) := by
      change s.regs R.k + 65536 = _; omega
    obtain ⟨t,run,preserved,done⟩ := field_loop h keep step more j va vb vc
    have again : (fieldStep s).regs R.i < 16 := j.symm ▸ step
    exact ⟨t,.store (.store (.store (.assign (.assign (.assign (.assign
      (.yes (decide_eq_true again) run))))))),frame.trans preserved,done⟩
  · have last : ¬ (fieldStep s).regs R.i < 16 := by omega
    exact ⟨fieldStep s,.store (.store (.store (.assign (.assign (.assign (.assign
      (.no (decide_eq_false last) .refl))))))),frame,keep,(show i+1 = 16 by omega) ▸ more⟩
termination_by 16 - i

private def homeStep (s : St) :=
  let t := store s (8950300 + s.regs R.i) (s.regs R.val)
  let t := setReg t R.val (s.regs R.val + 32768)
  setReg t R.i (s.regs R.i + 1)

private def Homes (m : Nat → Nat) (i : Nat) :=
  ∀ j < i, m (8950300 + j) = 163840 + 32768 * j

private theorem home_loop {s : St} {i : Nat} (h : Input p raw) (ready : Setup p raw s)
    (v : VectorFields s.mem 16) (hi : i < 27) (rs : Homes s.mem i)
    (idx : s.regs R.i = i) (a : s.regs R.val = 163840 + 32768 * i) :
    ∃ t, Run B.home s B.opcodes t ∧ LowFrame s.mem t.mem ∧ Setup p raw t ∧
      VectorFields t.mem 16 ∧ Homes t.mem 27 := by
  have mem : ∀ k < 8950300, (homeStep s).mem k = s.mem k := by
    intro k hk
    simp only [homeStep, setReg, store, Isa.upd, ite_eq_right (by omega : k ≠ 8950300 + s.regs R.i)]
  have frame : LowFrame s.mem (homeStep s).mem := fun k hk _ => mem k (by omega)
  have keep : Setup p raw (homeStep s) := ready.keep h (fun k hk => mem k (by omega)) (by
    intro r wi wv _ _; simp [homeStep, setReg, store, wi, wv])
  have more : Homes (homeStep s).mem (i+1) := by
    intro j hj
    simp only [homeStep, setReg, store, Isa.upd, idx, a]
    split
    · omega
    · exact rs _ (by omega)
  have j : (homeStep s).regs R.i = i + 1 := congrArg (· + 1) idx
  by_cases step : i+1 < 27
  · have va : (homeStep s).regs R.val = 163840 + 32768 * (i+1) := by
      change s.regs R.val + 32768 = _; omega
    obtain ⟨t,run,preserved,done⟩ := home_loop h keep (v.keep mem) step more j va
    have again : (homeStep s).regs R.i < 27 := j.symm ▸ step
    exact ⟨t,.store (.assign (.assign (.yes (decide_eq_true again) run))),frame.trans preserved,done⟩
  · have last : ¬ (homeStep s).regs R.i < 27 := by omega
    exact ⟨homeStep s,.store (.assign (.assign (.no (decide_eq_false last) .refl))),
      frame,keep,v.keep mem,(show i+1 = 27 by omega) ▸ more⟩
termination_by 27 - i

private def constants (s : St) :=
  let s := store (store s 8950422 33554519) 8950423 167772247
  let s := store (store s 8950424 2516590679) 8950425 637534295
  let s := store (store s 8950426 704643159) 8950427 771752023
  store (store s 8950428 2516582487) 8950429 2717909079

private theorem opcodes (h : Input p raw) (ready : Setup p raw s)
    (v : VectorFields s.mem 16) (rs : Homes s.mem 27) :
    Run B.opcodes s B.cursors (constants s) ∧ LowFrame s.mem (constants s).mem ∧
      Setup p raw (constants s) ∧ Tables (constants s).mem := by
  have mem : ∀ k < 8950422, (constants s).mem k = s.mem k := by
    intro k hk
    simp only [constants, store, Isa.upd]
    repeat rw [ite_eq_right (by omega)]
  have new := v.keep (m' := (constants s).mem) fun k hk => mem k (by omega)
  refine ⟨.store (.store (.store (.store (.store (.store (.store (.store .refl))))))),
    fun k hk _ => mem k (by omega),ready.keep h (fun k hk => mem k (by omega)) (by intros; rfl),
    new.vd,new.vs2,new.vs1,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro k hk; rw [mem _ (by omega),rs _ hk]

private def initial (s : St) :=
  setReg (setReg (setReg (setReg s R.i 0) R.val 0) R.j 0) R.k 0

private def second (s : St) := setReg (setReg s R.i 0) R.val 163840

/-- Both loops and the eight fixed opcode writes, independent of the old
scratch contents, while retaining all staged counts and streams. -/
theorem setup_tables_frame (h : Input p raw) (ready : Setup p raw s) :
    ∃ t, Run B.setup s B.cursors t ∧ LowFrame s.mem t.mem ∧ Setup p raw t ∧ Tables t.mem := by
  have enter : Run B.setup s B.fields (initial s) :=
    .assign (.assign (.assign (.assign (.label .refl))))
  have first : Setup p raw (initial s) := ready.keep h (by intros; rfl) (by
    intro r wi wv wj wk; simp [initial, setReg, wi, wv, wj, wk])
  obtain ⟨u,left,f1,keep,v⟩ := field_loop h first (i := 0) (by decide)
    ⟨by intros; omega,by intros; omega,by intros; omega⟩ rfl rfl rfl rfl
  have next : Run B.homes u B.home (second u) := .assign (.assign (.label .refl))
  have again : Setup p raw (second u) := keep.keep h (by intros; rfl) (by
    intro r wi wv _ _; simp [second, setReg, wi, wv])
  obtain ⟨z,right,f2,posted,v',rs⟩ := home_loop h again v (i := 0) (by decide)
    (by intro j hj; omega) rfl rfl
  obtain ⟨last,f3,result⟩ := opcodes h posted v' rs
  exact ⟨_,enter.trans (left.trans (next.trans (right.trans last))),f1.trans (f2.trans f3),result⟩

theorem setup_tables (h : Input p raw) (ready : Setup p raw s) :
    ∃ t, Run B.setup s B.cursors t ∧ Setup p raw t ∧ Tables t.mem := by
  obtain ⟨_,path,_,result⟩ := setup_tables_frame h ready
  exact ⟨_,path,result⟩

private def cursors (s : St) :=
  let t := setReg (setReg s R.src (s.regs R.image)) R.rv (s.regs R.body)
  setReg (setReg (setReg t R.out 9000000) R.row 0) R.pc 0

/-- From the real packet, arbitrary dirty scratch and arbitrary registers
to the very first `record` cursor. No empty table or output precondition. -/
theorem startup_frame (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.record t ∧ LowFrame s.mem t.mem ∧ Started p raw t := by
  obtain ⟨u,prefixRun,ready,f1⟩ := entry_setup_frame h data
  obtain ⟨z,fill,f2,kept,tables⟩ := setup_tables_frame h ready
  have last : Run B.cursors z B.record (cursors z) :=
    .assign (.assign (.assign (.assign (.assign (.label .refl)))))
  exact ⟨_,prefixRun.trans (fill.trans last),f1.trans f2,kept.packet.plans,kept.packet.isa,
    kept.packet.payload,kept.packet.entries,tables,kept.status,kept.plan,kept.image,
    kept.body,kept.stop,kept.table,kept.image,kept.body,rfl,rfl,rfl,kept.n⟩

theorem startup (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.record t ∧ Started p raw t := by
  obtain ⟨_,path,_,result⟩ := startup_frame h data
  exact ⟨_,path,result⟩

end FormLang.Stage2.SimdGuest
