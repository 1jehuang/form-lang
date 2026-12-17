import FormLang.Stage2.RegisterGuestEmitRun
import FormLang.Stage2.RegisterGuestWireLayout
import FormLang.Stage2.NamedControl
import FormLang.Stage2.NamedVectorStatus

/-!
# The running register assembler, `finish` through `halt`

The input cut describes raw first-pass RAM only. The index, powers,
relative jumps, decimal conversion, bounds checks and publication are
executed here. `NamedControl` and `NamedVector` specify the bytes, not a
replacement implementation of those loops. These are named source paths,
not an assumption that arbitrary executions on a finite machine are safe.
-/
namespace FormLang.Stage2.RegisterGuest.Emit
open NamedParse (Bytes)
open NamedScalar (sysA)
open Simd.Relocation (reserve)

variable {xs : Bytes} {d : Dict} {s : St}

private theorem vector_body {p : NamedVector.Program} (ok : NamedVector.Ready p) :
    (Wire.vector p).length ≠ p.entry := by
  have pos := mt (NamedVector.zero_size _).mp ok.body
  rw [Wire.length_vector,NamedVector.Program.count]; omega

theorem scalar_finished {p : NamedControl.Program} (h : NamedControl.Admitted xs p)
    (ready : Wire.ScalarReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Finished [] (sysA p.code) p.code t := by
  have ok := h.valid
  have complete := (Wire.complete_scalar p).mpr ok.bound
  obtain ⟨t,run,res⟩ := linked ready (by rw [Wire.length_scalar]; exact Nat.ne_of_gt ok.body)
    (by rw [Wire.length_scalar]; exact ok.room) (by decide)
    (Wire.sound_scalar p ok.homes ok.limits ok.room) complete
  rw [Wire.render_scalar] at res
  exact ⟨t,run,res.accept complete h.2.output⟩

theorem vector_finished {p : NamedVector.Program} (h : NamedVector.Admitted xs p)
    (ready : Wire.VectorReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Finished p.records p.text (reserve p.image) t := by
  have small := (NamedVector.lower_iff.mp h.lowered).2.1
  have complete := (Wire.complete_vector p).mpr h.checked.bound
  obtain ⟨t,run,res⟩ := linked ready (vector_body h.checked.toReady)
    (by rw [Wire.length_vector]; exact small) (Wire.records_room p small)
    (Wire.sound_vector p h.checked.limits small) complete
  rw [Wire.render_vector] at res
  exact ⟨t,run,res.accept complete h.output⟩

theorem scalar {p : NamedControl.Program} (h : NamedControl.Admitted xs p)
    (ready : Wire.ScalarReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Published [] (sysA p.code) t := by
  obtain ⟨t,run,done⟩ := scalar_finished h ready
  exact ⟨t,run,done.toPublished⟩

theorem vector {p : NamedVector.Program} (h : NamedVector.Admitted xs p)
    (ready : Wire.VectorReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Published p.records p.text t := by
  obtain ⟨t,run,done⟩ := vector_finished h ready
  exact ⟨t,run,done.toPublished⟩

/-- On overflow the whole text is not available in RAM. If the first
unbound reference is encountered sooner, its row never starts. -/
theorem reject {tab addr : NamedControl.Table} {rs : List Wire.Row} {entry : Nat} {ws : List Nat}
    (ready : Wire.Ready d tab rs entry ws s) (body : rs.length ≠ entry)
    (small : rs.length < 16384) (room : ws.length ≤ 65536)
    (sound : Wire.Sound tab addr rs.length 0 rs)
    (bad : ¬Wire.Complete tab rs ∨ Resource.maxText < (sysA (Wire.render addr 0 rs)).length) :
    ∃ t, Run B.finish s B.halt t ∧ Live ws ((requested tab addr rs).take 131072) t := by
  obtain ⟨t,run,res⟩ := finish ready body small room sound
  refine ⟨t,run,res.reject ?_⟩
  by_cases bound : Wire.Complete tab rs
  · right; rw [requested_eq bound]; exact bad.resolve_left (fun no => no bound)
  · exact .inl bound

theorem scalar_late {p : NamedControl.Program} (homes : p.names.length ≤ 26)
    (limits : ∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16)
    (body : 0 < NamedControl.size p.body) (small : NamedControl.size p.body < 16384)
    (bad : (∃ x ∈ NamedControl.references p.body, x ∉ NamedControl.labels p.body) ∨
      Resource.maxText < (sysA p.code).length) (ready : Wire.ScalarReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Live []
      ((requested (NamedControl.fields p.body) (NamedControl.target p.body) (Wire.scalar p)).take 131072) t := by
  apply reject ready (by rw [Wire.length_scalar]; exact Nat.ne_of_gt body)
    (by rw [Wire.length_scalar]; exact small) (by decide) (Wire.sound_scalar p homes limits small)
  rw [Wire.complete_scalar,Wire.render_scalar]
  rcases bad with ⟨x,used,undef⟩ | over
  · exact .inl fun all => undef (all x used)
  · exact .inr over

theorem vector_late {p : NamedVector.Program} (ok : NamedVector.Ready p) (small : p.count < 16384)
    (bad : (∃ x ∈ NamedVector.references p.body, x ∉ NamedVector.labels p.body) ∨
      Resource.maxText < p.text.length) (ready : Wire.VectorReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ Live p.records
      ((requested (NamedControl.fields p.layout) p.target (Wire.vector p)).take 131072) t := by
  apply reject ready (vector_body ok) (by rw [Wire.length_vector]; exact small)
    (Wire.records_room p small) (Wire.sound_vector p ok.limits small)
  rw [Wire.complete_vector,Wire.render_vector]
  rcases bad with ⟨x,used,undef⟩ | over
  · exact .inl fun all => undef (all x used)
  · exact .inr over

/-- The two real status cells agree with the vector assembler's status
model on both successful and late-failing paths. -/
theorem vector_status {p : NamedVector.Program} (hit : NamedVector.reached xs = some p)
    (ready : Wire.VectorReady d p s) :
    ∃ t, Run B.finish s B.halt t ∧ (t.mem 524285,t.mem 524287) = NamedVector.status xs := by
  obtain ⟨parsed,ok,small⟩ := NamedVector.reached_iff.mp hit
  by_cases good : NamedVector.Admitted xs p
  · obtain ⟨t,run,h⟩ := vector good ready
    exact ⟨t,run,by rw [good.status,h.split,h.total]⟩
  · have zero : (NamedVector.status xs).2 = 0 := by
      apply NamedVector.total_zero.mpr
      rintro ⟨q,h⟩
      cases parsed.unique h.parsed
      exact good h
    obtain ⟨plan,_,bad⟩ := NamedVector.late_failure parsed ok small
    obtain ⟨t,run,h⟩ := vector_late ok small (bad.mp zero) ready
    exact ⟨t,run,Prod.ext (h.split.trans plan.symm) (h.total.trans zero.symm)⟩

end FormLang.Stage2.RegisterGuest.Emit
