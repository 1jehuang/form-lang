import FormLang.Stage2.NamedVectorLayout

/-!
# Two-pass mixed assembly

`lower` computes word pointers, catches duplicate labels, then resolves
references using the indexed scalar row table. `Checked` is instead a
source condition. It never assumes the result of any of these passes.
The output length guard on decimal Sys text is separate.
-/
namespace FormLang.Stage2.NamedVector
open NamedControl (Cmd Table Bounds ptr)
open Simd.Relocation (Row reserve)

variable {n m : Nat} {p : Program} {image : List Row}

def Stmt.Safe : Stmt n m → Prop
  | .control c => n + c.need ≤ 27 ∧ c.depth ≤ 16
  | .vector a => a.Safe

def Stmt.ok : Stmt n m → Bool
  | .control c => c.ok
  | .vector a => a.ok

theorem Stmt.ok_iff (s : Stmt n m) (homes : n ≤ 26) : s.ok = true ↔ s.Safe := by
  cases s with
  | control c => exact c.ok_iff homes
  | vector a => exact a.ok_iff homes

/-- Only `Cmd.link` may change a row. A vector emits the scalar setup
followed by its plan row, with no name left to patch. -/
def Stmt.link (homes : n ≤ 26) (groups : m ≤ 16) (t : Table) (last k : Nat) :
    Stmt n m → Option (List Row)
  | .control c => (c.link t last k).map (List.map Row.scalar)
  | .vector a => some ((Stmt.vector a).emit homes groups (fun _ => 0) k)

def linkFrom (homes : n ≤ 26) (groups : m ≤ 16) (t : Table) (last k : Nat) :
    List (Stmt n m) → Option (List Row)
  | [] => some []
  | s :: ss => (s.link homes groups t last k).bind fun head =>
      (linkFrom homes groups t last (k + s.width) ss).map (head ++ ·)

private theorem link_iff (p : Program) (homes : n ≤ 26) (groups : m ≤ 16)
    (s : Stmt n m) (k : Nat) (room : k + s.width ≤ p.count) :
    s.link homes groups (NamedControl.fields p.layout) p.count k = some image ↔
      (∀ x, s.uses = some x → x ∈ labels p.body) ∧ image = s.emit homes groups p.target k := by
  cases s with
  | vector a => simp [Stmt.link, Stmt.uses, Stmt.emit, eq_comm]
  | control c =>
    rw [Stmt.link, Option.map_eq_some_iff, ← p.size_layout, ← p.labels_layout]
    have bound : k + c.width ≤ NamedControl.size p.layout := by rw [p.size_layout]; exact room
    simp only [NamedControl.link_iff c k bound, Stmt.uses, Stmt.emit, Program.target]
    constructor
    · rintro ⟨_, ⟨refs, rfl⟩, rfl⟩; exact ⟨refs, rfl⟩
    · rintro ⟨refs, rfl⟩; exact ⟨_, ⟨refs, rfl⟩, rfl⟩

theorem second_pass (p : Program) (homes : n ≤ 26) (groups : m ≤ 16)
    (ss : List (Stmt n m)) (k : Nat) (room : k + size ss ≤ p.count) :
    linkFrom homes groups (NamedControl.fields p.layout) p.count k ss = some image ↔
      (∀ x ∈ references ss, x ∈ labels p.body) ∧ image = emitFrom homes groups p.target k ss := by
  rw [references, List.forall_mem_filterMap]
  induction ss generalizing k image with
  | nil => simp [linkFrom, emitFrom, eq_comm]
  | cons s ss ih =>
    rw [size] at room
    rw [linkFrom, emitFrom, List.forall_mem_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨head, hit, more⟩
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp more
      obtain ⟨one, rfl⟩ := (link_iff p homes groups s k (by omega)).mp hit
      obtain ⟨others, rfl⟩ := (ih _ (by omega)).mp rest
      exact ⟨⟨one, others⟩, rfl⟩
    · rintro ⟨⟨one, others⟩, rfl⟩
      exact ⟨_, (link_iff p homes groups s k (by omega)).mpr ⟨one, rfl⟩,
        Option.map_eq_some_iff.mpr ⟨_, (ih _ (by omega)).mpr ⟨others, rfl⟩, rfl⟩⟩

structure Ready (p : Program) : Prop where
  body : ¬ ∀ s ∈ p.body, ∃ x, s = .control (.label x)
  limits : ∀ s ∈ p.body, s.Safe
  distinct : (labels p.body).Nodup

structure Checked (p : Program) : Prop extends Ready p where
  bound : ∀ x ∈ references p.body, x ∈ labels p.body

/-- `gap` is now the PC *after* the entire setup. The final `next_line`
check is strict even when the last input was a label or a reservation. -/
def prepare (p : Program) : Option Table :=
  if (ptr p.count ≠ ptr p.entry ∧ ptr p.count < 75536) ∧ p.body.all Stmt.ok then
    NamedControl.mark (fun _ => 0) 0 p.layout
  else none

def lower (p : Program) : Option (List Row) :=
  (prepare p).bind fun t =>
    (linkFrom p.declared.scalars.2.1 p.declared.bank.2.1 t p.count p.entry p.body).map
      (.vector (.init p.groups.length) :: ·)

private theorem pc_guard (p : Program) : ptr p.count ≠ ptr p.entry ∧ ptr p.count < 75536 ↔
    (¬ ∀ s ∈ p.body, ∃ x, s = .control (.label x)) ∧ p.count < 16384 := by
  rw [← zero_size]; unfold ptr Program.count; omega

theorem prepare_iff {t : Table} : prepare p = some t ↔
    Ready p ∧ p.count < 16384 ∧ t = NamedControl.fields p.layout := by
  have limits : p.body.all Stmt.ok = true ↔ ∀ s ∈ p.body, s.Safe := by
    simp only [List.all_eq_true, Stmt.ok_iff _ p.declared.scalars.2.1]
  rw [prepare]
  constructor
  · intro h
    split at h
    · rename_i guard
      obtain ⟨body, bound⟩ := (pc_guard _).mp guard.1
      obtain ⟨nd, rfl⟩ := (NamedControl.first_pass _ _).mp h
      rw [p.labels_layout] at nd
      exact ⟨⟨body, limits.mp guard.2, nd⟩, bound, rfl⟩
    · contradiction
  · rintro ⟨checked, bound, rfl⟩
    have nd : (NamedControl.labels p.layout).Nodup := by rw [p.labels_layout]; exact checked.distinct
    rw [ite_eq_left ⟨(pc_guard p).mpr ⟨checked.body, bound⟩, limits.mpr checked.limits⟩]
    exact (NamedControl.first_pass _ _).mpr ⟨nd, rfl⟩

theorem lower_iff : lower p = some image ↔ Checked p ∧ p.count < 16384 ∧ image = p.image := by
  have room : p.entry + size p.body ≤ p.count := Nat.le_refl _
  rw [lower]
  constructor
  · intro h
    obtain ⟨t, marked, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ready, bound, rfl⟩ := prepare_iff.mp marked
    obtain ⟨tail, linked, rfl⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨refs, rfl⟩ := (second_pass p _ _ _ _ room).mp linked
    exact ⟨⟨ready, refs⟩, bound, rfl⟩
  · rintro ⟨checked, bound, rfl⟩
    rw [prepare_iff.mpr ⟨checked.toReady, bound, rfl⟩, Option.bind_some,
      (second_pass p _ _ _ _ room).mpr ⟨checked.bound, rfl⟩]; rfl

theorem lower_reject : lower p = none ↔ ¬ (Checked p ∧ p.count < 16384) := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · rintro no ⟨ok, bound⟩; exact no _ (lower_iff.mpr ⟨ok, bound, rfl⟩)
  · intro bad rows hit
    obtain ⟨ok, bound, _⟩ := lower_iff.mp hit
    exact bad ⟨ok, bound⟩

/-- Covers every scalar row, including the last fence in any reservation,
and the index entry for the terminal label. -/
theorem pc_bounds (ok : lower p = some image) {i : Nat} (atRow : i ≤ (reserve image).length) :
    10000 ≤ ptr i ∧ ptr i < 75536 ∧ ptr i + 100000 < 175536 := by
  obtain ⟨_, bound, rfl⟩ := lower_iff.mp ok
  rw [p.count_eq] at atRow
  unfold ptr; omega

theorem invalid_labels (bad : ¬(labels p.body).Nodup ∨ ∃ x ∈ references p.body, x ∉ labels p.body) :
    lower p = none := by
  apply lower_reject.mpr
  rintro ⟨ok, _⟩
  rcases bad with dup | ⟨x, used, missing⟩
  · exact dup ok.distinct
  · exact missing (ok.bound x used)

theorem invalid_action {a : Action p.scalars.length p.groups.length}
    (occurs : Stmt.vector a ∈ p.body) (bad : ¬ a.Safe) : lower p = none :=
  lower_reject.mpr fun h => bad (h.1.limits _ occurs)

theorem setup_only (empty : ∀ s ∈ p.body, ∃ x, s = .control (.label x)) : lower p = none :=
  lower_reject.mpr fun h => h.1.body empty

end FormLang.Stage2.NamedVector
