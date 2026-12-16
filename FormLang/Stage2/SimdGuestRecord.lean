import FormLang.Stage2.SimdGuestRecordPatch
import FormLang.Stage2.SimdGuestPatchWidth

/-!
# Slot 37: record traversal

The old ISA index, native word offset, plan position and compact row
number advance at different rates. We recover all four at each visit to
`record`, including the terminal visit. Only the two intervening source
paths (`vector` and `scalar` to `emit`) are parameterized here.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

namespace Record
variable {p : List Row} {raw : List Nat} {i : Nat} {r : Row} {s t : St}

/-- No constraints on temporary registers or on stale cells past the live
prefixes. The marker for the current boundary still has to be written. -/
structure Inv (p : List Row) (raw : List Nat) (i : Nat) (s : St) : Prop where
  bound : i ≤ p.length
  memory : Memory p raw i (oldPC p i) i s.mem
  plan : s.regs R.plan = 8500003 + (cells (p.take i)).length
  image : s.regs R.image = imageBase p
  body : s.regs R.body = bodyBase p
  stop : s.regs R.end = tableBase p raw - 1
  table : s.regs R.table = tableBase p raw
  src : s.regs R.src = imageBase p + 4 * oldPC p i
  rv : s.regs R.rv = bodyBase p + offset p i
  out : s.regs R.out = 9000000 + 4 * i
  row : s.regs R.row = i
  pc : s.regs R.pc = oldPC p i
  n : s.regs R.n = groups p

theorem Inv.start (h : Started p raw s) : Inv p raw 0 s :=
  ⟨Nat.zero_le _, .start h, h.plan, h.image, h.body, h.stop, h.table, h.src, h.rv,
    h.out, h.row, h.pc, h.n⟩

/-- The native relocation lookup is checked *after* the store. The address
calculation is valid also for the terminal table entry. -/
theorem Inv.check (h : Inv p raw i s) (input : Input p raw) :
    Run B.record s (if s.regs R.src = s.regs R.body then B.finish else B.read) (mark s) ∧
      Memory p raw i (oldPC p i + 1) i (mark s).mem := by
  have marked := h.memory.marked input h.bound h.pc h.row
  refine ⟨mark_run ?_, marked⟩
  rw [h.table, h.pc, h.rv, h.body, input.table_at marked.kept.entries h.bound]
  omega

structure Reading (p : List Row) (raw : List Nat) (i : Nat) (s : St) : Prop where
  dispatch : Dispatch p raw i s
  memory : Memory p raw i (oldPC p i + 1) i s.mem
  out : s.regs R.out = 9000000 + 4 * i
  row : s.regs R.row = i
  values : ∀ {ins}, (reserve p)[oldPC p i]? = some ins → fields s = Isa.encode ins

private theorem loaded {ins : Isa.Instr} (data : At s.mem (s.regs R.src) (Isa.encode ins)) :
    fields (load s) = Isa.encode ins := by
  obtain ⟨op, d, a, b, eq⟩ := Isa.encode_eq ins
  rw [eq] at data ⊢
  simp only [At_cons] at data
  obtain ⟨ho, hd, ha, hb, _⟩ := data
  rw [← ho, ← hd, ← ha, ← hb]
  rfl

theorem Inv.read (h : Inv p raw i s) (input : Input p raw) (src : p[i]? = some r) :
    ∃ u, Run B.record s (if u.regs R.op = 5 then B.vector else B.scalar) u ∧
      Reading p raw i u ∧ Framed p raw s.mem u.mem := by
  obtain ⟨entry, mem⟩ := h.check input
  have room : s.regs R.src + 4 ≤ s.regs R.body := by
    have old := oldPC_lt (List.getElem?_eq_some_iff.mp src).choose
    rw [h.src, h.body, bodyBase, Isa.assemble_length]
    omega
  have live : s.regs R.rv < s.regs R.end := by
    have pos := input.words_pos src
    have fit := input.offset_le (i+1)
    rw [offset_succ src] at fit
    rw [h.rv, h.stop, tableBase]
    omega
  rw [ite_eq_right (show s.regs R.src ≠ s.regs R.body by omega)] at entry
  refine ⟨load (mark s), entry.trans (load_run live room),
    ⟨⟨mem.kept.plans, mem.kept.isa, mem.unread.tail, mem.kept.entries, mem.kept.tables,
      h.plan, h.image, h.body, h.stop, h.table, h.src, h.rv, h.pc, h.n⟩,
    mem, h.out, h.row, ?_⟩, Framed.marker h.pc h.bound⟩
  intro ins slot
  apply loaded
  change At (mark s).mem (s.regs R.src) _
  rw [h.src]
  exact encoded mem.kept.isa slot

/-- A decoded scalar reservation cannot dispatch as a fence, even if the
remaining three cells would also be accepted by the raw decoder. -/
private theorem not_fence {ins : Isa.Instr} (input : Input p raw)
    (src : p[i]? = some (.scalar ins)) (data : fields s = Isa.encode ins) : s.regs R.op ≠ 5 := by
  intro bad
  have decode := Isa.decode1_encode ins
  rw [← data, fields, bad] at decode
  change some (Isa.Instr.basic .fence) = some ins at decode
  rw [← Option.some.inj decode] at src
  exact input.valid.no_fence (List.mem_iff_getElem?.mpr ⟨i, src⟩)

theorem Reading.handle (h : Reading p raw i s) (vector : VectorCut) (scalar : ScalarCut)
    (input : Input p raw) (src : p[i]? = some r) :
    ∃ t, Run (if s.regs R.op = 5 then B.vector else B.scalar) s B.emit t ∧ Emit r s t ∧
      Memory p raw (i+1) (oldPC p (i+1)) i t.mem ∧ Framed p raw s.mem t.mem := by
  cases r with
  | vector v =>
    have read := h.values (reserve_fence src v.width_pos)
    have op : s.regs R.op = 5 := (List.cons.inj read).1
    rw [ite_eq_left op]
    obtain ⟨t, run, ready, replaced⟩ := vector input src h.dispatch
    exact ⟨t, run, ready, h.memory.vector input src h.dispatch replaced,
      .patch input src h.dispatch replaced⟩
  | scalar ins =>
    have read := h.values (reserve_scalar src)
    rw [ite_eq_right (not_fence input src read)]
    obtain ⟨t, run, ready, same⟩ := scalar input src h.dispatch read
    exact ⟨t, run, ready, h.memory.scalar input src same, fun a _ _ _ => congrFun same a⟩

/-- One store group appends the row with its old absolute branch target.
The `-1` in the subpath contract counts only interior reservation slots. -/
theorem Reading.resume (h : Reading p raw i s) (input : Input p raw) (src : p[i]? = some r)
    (ready : Emit r s t) (mem : Memory p raw (i+1) (oldPC p (i+1)) i t.mem) :
    Inv p raw (i+1) (emit t) := by
  have pos := r.old_pos
  have out := ready.out.trans h.out
  have values := ready.values
  rw [h.dispatch.pc] at values
  refine ⟨(List.getElem?_eq_some_iff.mp src).choose, mem.push input src out values, ?_,
    ready.image.trans h.dispatch.image, ready.body.trans h.dispatch.body,
    ready.stop.trans h.dispatch.stop, ready.table.trans h.dispatch.table, ?_, ?_, ?_, ?_, ?_,
    ready.n.trans h.dispatch.n⟩
  · change t.regs R.plan = _
    rw [ready.plan, h.dispatch.plan, List.take_add_one, src]
    change _ = 8500003 + (cells (p.take i ++ [r])).length
    rw [Patch.cells_append, List.length_append, Nat.add_assoc]
  · change t.regs R.src + 4 = _
    rw [ready.src, h.dispatch.src, oldPC_succ src]
    omega
  · change t.regs R.rv = _
    rw [ready.rv, h.dispatch.rv, offset_succ src, Nat.add_assoc]
  · change t.regs R.out + 4 = _
    rw [out]; omega
  · change t.regs R.row + 1 = _
    rw [ready.row, h.row]
  · change t.regs R.pc + 1 = _
    rw [ready.pc, h.dispatch.pc, oldPC_succ src]
    omega

theorem Inv.step (h : Inv p raw i s) (vector : VectorCut) (scalar : ScalarCut)
    (input : Input p raw) (src : p[i]? = some r) :
    ∃ u, Run B.record s B.record u ∧ Inv p raw (i+1) u ∧ Framed p raw s.mem u.mem := by
  obtain ⟨u, first, read, marked⟩ := h.read input src
  obtain ⟨t, middle, ready, mem, body⟩ := read.handle vector scalar input src
  have limit := (List.getElem?_eq_some_iff.mp src).choose
  exact ⟨emit t, first.trans (middle.trans (emit_run t)), read.resume input src ready mem,
    marked.trans (body.trans (.output (ready.out.trans read.out) limit))⟩

theorem traverse (vector : VectorCut) (scalar : ScalarCut) (input : Input p raw)
    (start : Started p raw s) (bound : i ≤ p.length) :
    ∃ t, Run B.record s B.record t ∧ Inv p raw i t ∧ Framed p raw s.mem t.mem := by
  induction i with
  | zero => exact ⟨s, .refl, .start start, fun _ _ _ _ => rfl⟩
  | succ i ih =>
    have lt : i < p.length := bound
    obtain ⟨u, run, inv, before⟩ := ih (Nat.le_of_lt lt)
    obtain ⟨t, step, next, after⟩ := inv.step vector scalar input (List.getElem?_eq_getElem lt)
    exact ⟨t, run.trans step, next, before.trans after⟩

theorem Inv.finish (h : Inv p raw p.length s) (input : Input p raw) :
    Run B.record s B.finish (mark s) ∧ Finished p raw (mark s) := by
  obtain ⟨run, mem⟩ := h.check input
  have stop : s.regs R.src = s.regs R.body := by
    rw [h.src, h.body, bodyBase, Isa.assemble_length, oldPC_terminal]
  rw [ite_eq_left stop] at run
  obtain ⟨map, pending, payload⟩ := mem.full input
  refine ⟨run, ?_, h.row, ?_, h.body, h.stop, h.out, h.pc.trans (oldPC_terminal p),
    map, pending, payload, mem.kept.status⟩
  · change s.regs R.plan = s.regs R.image
    rw [h.plan, h.image, List.take_length]; rfl
  · change s.regs R.rv = s.regs R.end
    rw [h.rv, h.stop, tableBase, input.scalar.size.1]
    omega

end Record

/-- In addition to recovering all three streams, preserve every address
outside their exact bounds, even in a reused arena. -/
theorem records_frame (vector : VectorCut) (scalar : ScalarCut) {p raw s}
    (input : Input p raw) (start : Started p raw s) :
    ∃ t, Run B.record s B.finish t ∧ Finished p raw t ∧ Record.Framed p raw s.mem t.mem := by
  obtain ⟨t, run, inv, frame⟩ := Record.traverse vector scalar input start (Nat.le_refl p.length)
  obtain ⟨last, done⟩ := inv.finish input
  exact ⟨_, run.trans last, done, frame.trans (.marker inv.pc inv.bound)⟩

/-- The shipped record loop always reaches `finish` on this input class.
Neither a return nor an output from the guest is a hypothesis. -/
theorem records (vector : VectorCut) (scalar : ScalarCut) : RecordCut := by
  intro p raw s input start
  obtain ⟨t, run, done, _⟩ := records_frame vector scalar input start
  exact ⟨t, run, done⟩

end FormLang.Stage2.SimdGuest
