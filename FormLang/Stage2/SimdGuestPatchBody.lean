import FormLang.Stage2.SimdGuestPatchStore

/-!
# Slot 37: operation selection and the replacement words

The stores use the actual contents of the guest's setup tables. For a
binary instruction the code word is `Simd.Rvv.rvword` in vs2/vs1 order.
A store transfer first writes the load instruction, then replaces it in
the same eighth cell. No transfer behavior on hardware is assumed here.
-/
namespace FormLang.Stage2.SimdGuest.Patch
open Simd.Relocation
open Simd (Bin Reg)

variable {s : St} {v : Plan}

private theorem unpack {op d a b : Nat} (h : fields s = [op, d, a, b]) :
    s.regs R.op = op ∧ s.regs R.d = d ∧ s.regs R.a = a ∧ s.regs R.b = b := by
  simpa only [fields, List.cons.injEq, and_true] using h

private def target (tag : Nat) : Cursor :=
  if tag = 17 then B.move else if tag = 18 then B.complement else
  if tag = 19 then B.splat else if tag < 22 then B.transfer else B.binary_patch

private theorem route {tag : Nat} (op : s.regs R.op = tag) (lo : 17 ≤ tag) :
    Run B.patch s (target tag) (dest s) := by
  subst tag
  refine Run.no (decide_eq_false (show s.regs R.op ≠ 16 by omega)) (Run.assign ?_)
  unfold target
  split
  · rename_i h; exact Run.yes (l := .move) (decide_eq_true h) Run.refl
  rename_i h
  refine Run.no (decide_eq_false h) ?_
  split
  · rename_i h; exact Run.yes (l := .complement) (decide_eq_true h) Run.refl
  rename_i h
  refine Run.no (decide_eq_false h) ?_
  split
  · rename_i h; exact Run.yes (l := .splat) (decide_eq_true h) Run.refl
  rename_i h
  refine Run.no (decide_eq_false h) ?_
  split
  · rename_i h; exact Run.yes (l := .transfer) (decide_eq_true h) Run.refl
  rename_i h
  exact Run.no (decide_eq_false h) Run.refl

private theorem move (tab : Tables s.mem) (d a : Reg)
    (h : fields s = (Plan.mov d a).cells) : Run B.patch s B.advance (written s (.mov d a)) := by
  obtain ⟨op, hd, ha, _⟩ := unpack h
  apply (route op (by decide)).trans
  apply Run.store; apply Run.jump (l := .advance)
  change Run B.advance (store (dest s) (s.regs R.rv)
    (1577058391 + s.mem (8950000 + s.regs R.d) + s.mem (8950200 + s.regs R.a))) _ _
  rw [hd, ha, tab.vd _ d.isLt, tab.vs1 _ a.isLt]; exact Run.refl

private theorem complement (tab : Tables s.mem) (d a : Reg)
    (h : fields s = (Plan.complement d a).cells) :
    Run B.patch s B.advance (written s (.complement d a)) := by
  obtain ⟨op, hd, ha, _⟩ := unpack h
  apply (route op (by decide)).trans
  apply Run.store; apply Run.jump (l := .advance)
  change Run B.advance (store (dest s) (s.regs R.rv)
    (772780119 + s.mem (8950000 + s.regs R.d) + s.mem (8950100 + s.regs R.a))) _ _
  rw [hd, ha, tab.vd _ d.isLt, tab.vs2 _ a.isLt]; exact Run.refl

private theorem splat (tab : Tables s.mem) (d : Reg) (a : Fin 27)
    (h : fields s = (Plan.splat d a).cells) : Run B.patch s B.advance (written s (.splat d a)) := by
  obtain ⟨op, hd, ha, _⟩ := unpack h
  apply (route op (by decide)).trans
  apply Run.store; apply Run.jump (l := .advance)
  change Run B.advance (store (dest s) (s.regs R.rv)
    (1577074775 + s.mem (8950000 + s.regs R.d) + s.mem (8950300 + s.regs R.a))) _ _
  rw [hd, ha, tab.vd _ d.isLt, tab.rs1 _ a.isLt]; exact Run.refl

private theorem opcode (tab : Tables s.mem) (f : Bin) (d a b : Reg) :
    ∃ tag, (Plan.bin f d a b).cells = [tag, d.val, a.val, b.val] ∧ 22 ≤ tag ∧
      s.mem (8950400 + tag) = Simd.Rvv.rvword f 0 0 0 := by
  cases f <;> refine ⟨_, rfl, by decide, ?_⟩
  · exact tab.add
  · exact tab.sub
  · exact tab.mul
  · exact tab.band
  · exact tab.bor
  · exact tab.bxor
  · exact tab.shl
  · exact tab.shr

private theorem binary (tab : Tables s.mem) (f : Bin) (d a b : Reg)
    (h : fields s = (Plan.bin f d a b).cells) :
    Run B.patch s B.advance (written s (.bin f d a b)) := by
  obtain ⟨tag, eq, high, code⟩ := opcode tab f d a b
  obtain ⟨op, hd, ha, hb⟩ := unpack (h.trans eq)
  have toBin := route op (by omega)
  have hit : target tag = B.binary_patch := by
    unfold target
    repeat' first | rfl | omega | split
  rw [hit] at toBin
  apply toBin.trans
  apply Run.store; apply Run.jump (l := .advance)
  change Run B.advance (store (dest s) (s.regs R.rv)
    (s.mem (8950400 + s.regs R.op) + s.mem (8950000 + s.regs R.d) +
      s.mem (8950100 + s.regs R.a) + s.mem (8950200 + s.regs R.b))) _ _
  rw [op, hd, ha, hb, code, tab.vd _ d.isLt, tab.vs2 _ a.isLt, tab.vs1 _ b.isLt]
  exact Run.refl

private theorem overwritten (s : St) (a x y : Nat) :
    Run B.advance (store (store s a x) a y) B.advance (store s a y) := by
  have eq : store (store s a x) a y = store s a y := by
    refine NamedScalar.State.ext rfl ?_
    funext i
    by_cases h : i = a <;> simp [store, Isa.upd, h]
  rw [eq]; exact Run.refl

private def firstSeven (s : St) (a : Nat) : St :=
  let words := [1079395 + a, 2123875 + a, 3754951187 + a, 2258019, 1048691, 3150355 + a, 3277363]
  { address s with mem := put s.mem (s.regs R.rv) words }

private theorem transfer (s : St) :
    let a := s.mem (8950300 + s.regs R.a)
    let d := s.mem (8950000 + s.regs R.d)
    let last := if s.regs R.op = 20 then 33714183 else 33714215
    Run B.transfer (dest s) B.advance (store (firstSeven s a) (s.regs R.rv + 7) (last + d)) := by
  dsimp only
  apply Run.assign
  iterate 8 apply Run.store
  split
  · rename_i load
    exact Run.yes (l := .advance) (decide_eq_true load) Run.refl
  · rename_i storeOp
    refine Run.no (decide_eq_false storeOp) (Run.store (Run.label ?_))
    exact overwritten (firstSeven s (s.mem (8950300 + s.regs R.a))) (s.regs R.rv + 7)
      (33714183 + s.mem (8950000 + s.regs R.d)) (33714215 + s.mem (8950000 + s.regs R.d))

theorem patch (tab : Tables s.mem) (values : fields s = v.cells)
    (kind : v = .init (s.regs R.n) ∨ v.Valid (s.regs R.n))
    (groups : 0 < s.regs R.n ∧ s.regs R.n ≤ 16) (room : s.regs R.rv + v.width ≤ 8950000) :
    Run B.patch s B.advance (written s v) := by
  cases v with
  | init n =>
    rcases kind with eq | bad
    · cases eq
      exact setup tab (unpack values).1 groups.1 groups.2 room
    · contradiction
  | mov d a => exact move tab d a values
  | complement d a => exact complement tab d a values
  | splat d a => exact splat tab d a values
  | bin f d a b => exact binary tab f d a b values
  | load d a | store d a =>
    obtain ⟨op, hd, ha, _⟩ := unpack values
    apply (route op (by decide)).trans
    have stores := transfer s
    dsimp only at stores
    rw [op, hd, ha, tab.vd _ d.isLt, tab.rs1 _ a.isLt] at stores
    exact stores

end FormLang.Stage2.SimdGuest.Patch
