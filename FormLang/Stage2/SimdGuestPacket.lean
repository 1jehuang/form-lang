import FormLang.Stage2.SimdGuestBounds

/-! First slot-37 prefix. The three counts are read from the same cells as
the actual four streams. No register value or scratch initialization is
required. The checked end cursor points **at** the ECALL, not past it. -/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

variable {p : List Row} {raw : List Nat} {s : St} {m : Nat → Nat}

abbrev reservation (p : List Row) (raw : List Nat) :=
  frame (cells p) (Isa.assemble (reserve p)) raw (nativeTable p)

structure Packet (p : List Row) (raw : List Nat) (m : Nat → Nat) : Prop where
  plans : At m 8500003 (cells p)
  isa : At m (imageBase p) (Isa.assemble (reserve p))
  payload : At m (bodyBase p) raw
  entries : At m (tableBase p raw) (nativeTable p)

structure Setup (p : List Row) (raw : List Nat) (s : St) : Prop where
  packet : Packet p raw s.mem
  status : s.mem 524286 = 0
  plan : s.regs R.plan = 8500003
  image : s.regs R.image = imageBase p
  body : s.regs R.body = bodyBase p
  stop : s.regs R.end = tableBase p raw - 1
  table : s.regs R.table = tableBase p raw
  n : s.regs R.n = groups p

theorem Input.room (h : Input p raw) : 8500000 + (reservation p raw).length ≤ 8900000 := by
  have := h.space
  unfold tableBase bodyBase imageBase at this
  simp only [reservation, frame, List.length_cons, List.length_append]
  omega

private theorem spans (data : At m 8500000 (reservation p raw)) :
    m 8500000 = (cells p).length ∧ m 8500001 = (Isa.assemble (reserve p)).length ∧
    m 8500002 = raw.length ∧ Packet p raw m := by
  rw [reservation, frame, At_cons, At_cons, At_cons, At_append, At_append, At_append] at data
  obtain ⟨a,b,c,d,e,f,g⟩ := data
  exact ⟨a,b,c,d,e,f,g⟩

private theorem markers (h : Input p raw) (data : Packet p raw m) :
    m (tableBase p raw - 1) = 115 ∧ m 8500003 = 16 ∧ m (imageBase p) = 5 ∧
    m (bodyBase p) = 301990003 ∧ m 8500004 = groups p := by
  have head := h.header
  have last := at_cell data.payload head.2.2.2.1
  rw [show bodyBase p + (raw.length - 1) = tableBase p raw - 1 by
    rw [tableBase]; omega] at last
  have first := at_cell data.payload head.2.2.1
  have row : (reserve p)[0]? = some (.basic .fence) := by
    obtain ⟨n,tail,rfl,_⟩ := h.valid
    exact reserve_fence (i := 0) (j := 0) (v := .init n) rfl (Plan.width_pos _)
  have isa : (Isa.assemble (reserve p))[0]? = some 5 :=
    flat_slot Isa.encode row (j := 0) (by decide)
  have fence := at_cell data.isa isa
  obtain ⟨n,tail,rfl,_⟩ := h.valid
  exact ⟨last, data.plans 0 (by simp [cells, plans, Plan.cells]),
    fence, first, data.plans 1 (by simp [cells, plans, Plan.cells])⟩

private def reset (s : St) :=
  setReg (store (store (store s 524285 0) 524286 0) 524287 0) R.plan 8500003

private theorem counts (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    Run B.entry s B.pointers (reset s) ∧ At (reset s).mem 8500000 (reservation p raw) := by
  have rest : At (reset s).mem 8500000 (reservation p raw) :=
    At_upd_out (At_upd_out (At_upd_out data (.inl (by decide))) (.inl (by decide))) (.inl (by decide))
  obtain ⟨a,b,c,_⟩ := spans rest
  have lens := h.valid.capacities h.capacity
  have bound := h.capacity
  have head := h.header
  have limits : ¬ (reset s).mem 8500000 < 4 := by omega
  have upper : ¬ (reset s).mem 8500000 > 65536 := by omega
  have size : ¬ (reset s).mem 8500001 < 4 := by omega
  have cap : ¬ (reset s).mem 8500001 > 65536 := by omega
  have lower : ¬ (reset s).mem 8500002 < 2 := by omega
  have space : ¬ (reset s).mem 8500002 > 241664 := by omega
  exact ⟨.store (.store (.store (.assign (.no (decide_eq_false limits)
    (.no (decide_eq_false upper) (.no (decide_eq_false size) (.no (decide_eq_false cap)
    (.no (decide_eq_false lower) (.no (decide_eq_false space) .refl))))))))),rest⟩

private def pointers (s : St) : St :=
  let a := s.regs R.plan + s.mem 8500000
  let b := a + s.mem 8500001
  let c := b + s.mem 8500002 - 1
  setReg (setReg (setReg (setReg s R.image a) R.body b) R.end c) R.table (c+1)

private theorem checked (h : Input p raw) (data : Packet p raw s.mem)
    (status : s.mem 524286 = 0) (plan : s.regs R.plan = 8500003)
    (image : s.regs R.image = imageBase p) (body : s.regs R.body = bodyBase p)
    (stop : s.regs R.end = tableBase p raw - 1) (table : s.regs R.table = tableBase p raw) :
    ∃ t, Run B.markers s B.setup t ∧ t.mem = s.mem ∧ Setup p raw t := by
  obtain ⟨last,tag,fence,first,n⟩ := markers h data
  rw [← stop] at last
  rw [← plan] at tag
  rw [← image] at fence
  rw [← body] at first
  have count : s.mem (s.regs R.plan + 1) = groups p := by rw [plan]; exact n
  have good := h.groups_ok
  have pos : ¬ s.mem (s.regs R.plan + 1) = 0 := by omega
  have le : ¬ s.mem (s.regs R.plan + 1) > 16 := by omega
  refine ⟨setReg s R.n (s.mem (s.regs R.plan + 1)), ?_, rfl, data, status, plan, image, body,
    stop, table, count⟩
  exact .no (decide_eq_false (not_not_intro last)) (.no (decide_eq_false (not_not_intro tag))
    (.no (decide_eq_false (not_not_intro fence)) (.no (decide_eq_false (not_not_intro first))
    (.assign (.no (decide_eq_false pos) (.no (decide_eq_false le) .refl))))))

/-- The counted input, scratch tables and output live above the caller's
proof job area. Only the status triple may be written below the input. -/
def LowFrame (m m' : Nat → Nat) :=
  ∀ a, a < 8500000 → (a < 524285 ∨ 524287 < a) → m' a = m a

theorem LowFrame.trans {u v : Nat → Nat} (left : LowFrame m u) (right : LowFrame u v) : LowFrame m v :=
  fun a hi off => (right a hi off).trans (left a hi off)

theorem entry_setup_frame (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.setup t ∧ Setup p raw t ∧ LowFrame s.mem t.mem := by
  obtain ⟨start,rest⟩ := counts h data
  obtain ⟨a,b,c,packet⟩ := spans rest
  have go : Run B.pointers (reset s) B.markers (pointers (reset s)) :=
    .assign (.assign (.assign (.assign .refl)))
  have base : (reset s).regs R.plan = 8500003 := rfl
  have ib : (reset s).regs R.plan + (reset s).mem 8500000 = imageBase p := by
    rw [base,a]; rfl
  have bb : (reset s).regs R.plan + (reset s).mem 8500000 + (reset s).mem 8500001 =
      bodyBase p := by rw [ib,b]; rfl
  have stop : (pointers (reset s)).regs R.end = tableBase p raw - 1 := by
    change (reset s).regs R.plan + (reset s).mem 8500000 + (reset s).mem 8500001 +
      (reset s).mem 8500002 - 1 = _
    rw [bb,c]; rfl
  have table : (pointers (reset s)).regs R.table = tableBase p raw := by
    change (pointers (reset s)).regs R.end + 1 = _
    rw [stop, tableBase]
    have := h.header; omega
  obtain ⟨t,path,mem,ready⟩ := checked (s := pointers (reset s)) h packet rfl base ib bb stop table
  refine ⟨t,start.trans (go.trans path),ready,?_⟩
  intro i _ off
  rw [mem]
  change Isa.upd (Isa.upd (Isa.upd s.mem 524285 0) 524286 0) 524287 0 i = _
  simp only [Isa.upd,ite_eq_right (by omega : i ≠ 524285),ite_eq_right (by omega : i ≠ 524286),
    ite_eq_right (by omega : i ≠ 524287)]

theorem entry_setup (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.setup t ∧ Setup p raw t := by
  obtain ⟨_,path,ready,_⟩ := entry_setup_frame h data
  exact ⟨_,path,ready⟩

end FormLang.Stage2.SimdGuest
