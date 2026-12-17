import FormLang.Stage2.RegisterGuestWireLink

/-! Discharge the row-local static assumptions from the original named
layouts. This includes inputs with missing references: their source
`target` defaults to zero, but their physical field is the sentinel 0,
not `ptr 0`, and the guest does not emit a jump for them. -/
namespace FormLang.Stage2.RegisterGuest.Wire
open Isa
open NamedControl (Cmd Bounds Certified)
open NamedVector (Stmt)
open NamedParse (Bytes)

variable {n m k last : Nat} {addr : NamedControl.Table} {rs : List Row} {i : Instr}

private theorem clear_cmd (c : Cmd n) (hit : Row.fixed i ∈ cmd c) : Clear i := by
  have fixed : i ∈ c.fixed := by simpa [cmd] using hit
  cases c with
  | scalar l =>
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp fixed
    trivial
  | branch a x =>
    rw [Cmd.fixed,NamedControl.Test.fixed,List.mem_append] at fixed
    rcases fixed with first | gate
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp first
      trivial
    · unfold NamedControl.gate at gate
      split at gate <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at gate
      · rcases gate with rfl | rfl
        · trivial
        · rfl
      · subst i; trivial
  | label | jump => cases fixed

private theorem clear_fences (slots : Nat) (hit : Row.fixed i ∈ fences slots) : Clear i := by
  have eq := (List.mem_replicate.mp hit).2
  cases eq; trivial

private theorem clear_stmt (s : Stmt n m) (hit : Row.fixed i ∈ stmt s) : Clear i := by
  cases s with
  | control c => exact clear_cmd c hit
  | vector a =>
    rw [stmt,List.mem_append] at hit
    rcases hit with setup | slots
    · obtain ⟨b,_,eq⟩ := List.mem_map.mp setup
      cases eq; trivial
    · exact clear_fences _ slots

private theorem proper (layout : List (Cmd n)) (len : NamedControl.size layout = rs.length)
    (clean : ∀ i, Row.fixed i ∈ rs → Clear i) : ∀ r ∈ rs,
      r.Proper (NamedControl.fields layout) (NamedControl.target layout) rs.length := by
  intro r mem
  cases r with
  | fixed i => exact clean _ mem
  | ref x =>
    intro nz
    have bound : x ∈ NamedControl.labels layout := by
      by_cases hit : x ∈ NamedControl.labels layout
      · exact hit
      · exact False.elim (nz (NamedControl.field_zero.mpr hit))
    exact ⟨NamedControl.field_ptr bound,by rw [← len]; exact NamedControl.target_bound _ _⟩

private theorem segments {α : Type} (f : α → List Row) (xs : List α)
    (valid : ∀ x ∈ xs, ∀ j, j + (f x).length ≤ last → Bounds last j (render addr j (f x)))
    (room : k + (xs.flatMap f).length ≤ last) : Bounds last k (render addr k (xs.flatMap f)) := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append] at room
    rw [List.flatMap_cons,render_append]
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp valid
    apply (one k (by omega)).append
    rw [length_render]; exact ih tail (by omega)

private theorem fence_bounds (slots : Nat) : Bounds last k (List.replicate slots (.basic .fence)) := by
  induction slots generalizing k with
  | zero => trivial
  | succ slots ih => rw [List.replicate_succ]; exact ⟨trivial,ih⟩

private theorem certified (small : rs.length < 16384)
    (bounds : Bounds rs.length 0 (render addr 0 rs)) : Certified (render addr 0 rs) := by
  rw [Certified,length_render]; exact ⟨small,bounds⟩

theorem sound_scalar (p : NamedControl.Program) (homes : p.names.length ≤ 26)
    (limits : ∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16)
    (small : NamedControl.size p.body < 16384) :
    Sound (NamedControl.fields p.body) (NamedControl.target p.body) (scalar p).length 0 (scalar p) := by
  refine ⟨proper p.body (length_scalar p).symm ?_,?_⟩
  · intro i hit
    obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hit
    exact clear_cmd c mem
  · apply Certified.image_words
    apply certified (by rw [length_scalar]; exact small)
    apply segments cmd p.body _ (by rw [Nat.zero_add]; exact Nat.le_refl _)
    intro c mem j room
    rw [render_cmd]
    rw [length_cmd] at room
    exact NamedControl.emit_bounds homes c (limits c mem) _
      (fun x => by rw [length_scalar]; exact NamedControl.target_bound _ _) room

theorem sound_vector (p : NamedVector.Program) (limits : ∀ s ∈ p.body, s.Safe)
    (small : p.count < 16384) :
    Sound (NamedControl.fields p.layout) p.target (vector p).length 0 (vector p) := by
  refine ⟨proper p.layout (p.size_layout.trans (length_vector p).symm) ?_,?_⟩
  · intro i hit
    rcases List.mem_append.mp hit with init | body
    · exact clear_fences _ init
    · obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp body
      exact clear_stmt s mem
  · apply Certified.image_words
    apply certified (by rw [length_vector]; exact small)
    rw [length_vector,vector,render_append,render_fences,length_fences]
    apply (fence_bounds _).append
    rw [List.length_replicate,Nat.zero_add]
    apply segments stmt p.body _ (by rw [length_stmts]; exact Nat.le_refl _)
    intro s mem j room
    rw [render_stmt p.declared.scalars.2.1 p.declared.bank.2.1]
    rw [length_stmt] at room
    cases s with
    | control c =>
      rw [Stmt.emit,NamedVector.reserve_scalar]
      exact NamedControl.emit_bounds p.declared.scalars.2.1 c (limits _ mem) _ p.target_bound room
    | vector a =>
      rw [NamedVector.reserve_vector]
      exact (NamedControl.basic_bounds _ (NamedVector.Action.Safe.basic (limits _ mem))).append
        (fence_bounds _)

theorem complete_scalar (p : NamedControl.Program) :
    Complete (NamedControl.fields p.body) (scalar p) ↔
      ∀ x ∈ NamedControl.references p.body, x ∈ NamedControl.labels p.body := by
  simp [Complete,ref_scalar,NamedControl.field_zero]

theorem complete_vector (p : NamedVector.Program) :
    Complete (NamedControl.fields p.layout) (vector p) ↔
      ∀ x ∈ NamedVector.references p.body, x ∈ NamedVector.labels p.body := by
  simp [Complete,ref_vector,NamedControl.field_zero,p.labels_layout]

private theorem record_size (s : Stmt n m) : s.record.length ≤ 4 * s.width := by
  cases s with
  | control => exact Nat.zero_le _
  | vector a =>
    have len : a.record.length = 4 := by
      cases a with
      | store => rfl
      | assign _ rhs => cases rhs <;> rfl
    rw [Stmt.record,len,Stmt.width,NamedVector.Action.slots]
    split <;> omega

/-- Even on a missing label or text overflow, the first pass cannot
supply more prefix cells than there are words in the row buffer. -/
theorem records_room (p : NamedVector.Program) (small : p.count < 16384) :
    p.records.length ≤ 65536 := by
  have bound (ss : List (Stmt p.scalars.length p.groups.length)) :
      (ss.flatMap Stmt.record).length ≤ 4 * NamedVector.size ss := by
    induction ss with
    | nil => exact Nat.zero_le _
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,NamedVector.size]
      have := record_size s; omega
  rw [NamedVector.Program.records,List.length_append]
  change 4 + _ ≤ _
  rw [NamedVector.Program.count,NamedVector.Program.entry] at small
  have := bound p.body; omega

end FormLang.Stage2.RegisterGuest.Wire
