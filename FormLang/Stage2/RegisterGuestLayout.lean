import FormLang.Stage2.RegisterGuestBody
import FormLang.Stage2.RegisterGuestWireLayout

/-!
# Instantiate the physical first pass at the two parsed layouts

The scalar language is a sublanguage of mixed statements with no vector
homes. The vector language instead starts every source label *after*
its entire VINIT reservation, not merely after the setup record.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}

variable {rs : List MarkedRow} {n : Nat} {cs : List (Cmd n)}

def controls (cs : List (Cmd n)) : List (Stmt n 0) := cs.map Stmt.control

theorem control_size (cs : List (Cmd n)) : NamedVector.size (controls cs) = NamedControl.size cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (c.width + ·) ih

theorem control_labels (cs : List (Cmd n)) : NamedVector.labels (controls cs) = NamedControl.labels cs := by
  rw [NamedVector.labels,controls,List.filterMap_map]; rfl

theorem control_records (cs : List (Cmd n)) : (controls cs).flatMap Stmt.record = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem control_rows (cs : List (Cmd n)) : (controls cs).flatMap Wire.stmt = cs.flatMap Wire.cmd := by
  rw [controls,List.flatMap_map]; rfl

theorem control_body {body : List (Cmd ns.length)} (form : NamedControl.Body ns rs body) :
    NamedVector.Body ns [] rs (controls body) := by
  induction body generalizing rs with
  | nil => cases rs <;> exact form
  | cons c cs ih =>
    cases rs with
    | nil => contradiction
    | cons => exact ⟨form.1,ih form.2⟩

theorem control_safe (safe : ∀ c ∈ cs, n + c.need ≤ 27 ∧ c.depth ≤ 16) :
    ∀ c ∈ controls cs, c.Safe := by
  intro c hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  exact safe _ mem

theorem control_placed (nd : (NamedControl.labels cs).Nodup) :
    Placed (NamedControl.fields cs) 0 (controls cs) := by
  intro pre x post eq
  obtain ⟨lhs,rhs,rfl,rfl,tail⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨c,rest,rfl,head,rfl⟩ := List.map_eq_cons_iff.mp tail
  cases head
  have mem : x ∈ NamedControl.labels (lhs ++ .label x :: rest) :=
    NamedControl.label_mem.mpr (List.mem_append_right _ (List.mem_cons_self ..))
  rw [NamedControl.field_ptr mem,NamedControl.target_eq _ _ _ nd,Nat.zero_add]
  exact congrArg ptr (control_size lhs).symm

theorem pending_init {names : List Bytes} {tab : NamedControl.Table}
    (empty : ∀ x, x ∉ names → tab x = 0) (init : ReadyBody d ns vs rs s) : Pending d s tab names := by
  intro x known
  rw [init.labels _ known]; split
  · rfl
  · exact (empty _ ‹_›).symm

theorem scalar {p : NamedControl.Program} (a : ReadyBody d p.names [] rs s)
    (form : NamedControl.Body p.names rs p.body)
    (safe : ∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16)
    (nd : (NamedControl.labels p.body).Nodup) (room : NamedControl.size p.body < 16384) :
    ∃ t, Run B.next_line s B.finish t ∧ Wire.ScalarReady d p t := by
  have init : Frame d p.names [] rs s 0 [] [] := begin_frame a
  have marks : Pending d s (NamedControl.fields p.body) (NamedVector.labels (controls p.body)) := by
    rw [control_labels]
    exact pending_init (fun _ => NamedControl.field_zero.mpr) a
  obtain ⟨t,path,ready⟩ := walk init (control_body form) (control_safe safe)
    (by rw [control_labels]; exact nd) (control_placed nd) marks
    (by rw [control_size,List.length_nil,Nat.zero_add]; exact room) (by rw [control_records]; decide)
  rw [control_rows,control_records,List.nil_append] at ready
  exact ⟨_,path,ready⟩


variable {p : NamedVector.Program}

theorem vector_placed (nd : (NamedVector.labels p.body).Nodup) :
    Placed (NamedControl.fields p.layout) p.entry p.body := by
  intro pre x post eq
  have mem : x ∈ NamedControl.labels p.layout := by
    rw [p.labels_layout,NamedVector.label_mem,eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  rw [NamedControl.field_ptr mem]
  exact congrArg ptr (p.target_eq nd eq)

theorem vector (a : ReadyBody d p.scalars p.groups rs s) (form : NamedVector.Body p.scalars p.groups rs p.body)
    (safe : ∀ c ∈ p.body, c.Safe) (nd : (NamedVector.labels p.body).Nodup) (room : p.count < 16384) :
    ∃ t, Run B.next_line s B.finish t ∧ Wire.VectorReady d p t := by
  have init := begin_frame a
  rw [Pass.slots,Pass.vinit,ite_eq_right p.declared.nonempty,ite_eq_right p.declared.nonempty] at init
  have marks : Pending d s (NamedControl.fields p.layout) (NamedVector.labels p.body) := by
    rw [← p.labels_layout]
    exact pending_init (fun _ => NamedControl.field_zero.mpr) a
  have space := Wire.records_room p room
  rw [NamedVector.Program.records,List.length_append] at space
  exact walk init form safe nd (by rw [Wire.length_fences]; exact vector_placed nd) marks
    (by rw [Wire.length_fences]; exact room) space

end FormLang.Stage2.RegisterGuest.Body
