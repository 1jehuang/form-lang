import FormLang.Stage2.RegisterGuestLayout
import FormLang.Stage2.RegisterGuestPassSource
import FormLang.Stage2.RegisterGuestEmit

/-!
# Slot 8 from source words to the assembled image

One execution scans the input, resolves the declarations, walks the body,
indexes all the rows, resolves references and emits the exact two-part
payload. No coincidence of two assembly runs, pre-initialized scratch,
parsed token buffer or successful output test is assumed. These paths are
in the named semantics of registers.form; native safety is separate.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open NamedScalar (sysA)

variable {s : St} {xs ws text : Bytes} {p : NamedControl.Program} {q : NamedVector.Program}

theorem scalar_layout (parsed : NamedControl.Parsed xs p) (input : At s.mem 524288 (xs ++ [0]))
    (limits : ∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16)
    (distinct : (NamedControl.labels p.body).Nodup) (small : NamedControl.size p.body < 16384) :
    ∃ d t, Run B.entry s B.finish t ∧ Wire.ScalarReady d p t := by
  obtain ⟨d,_,_,path,ready,form⟩ := prepare_scalar_parsed parsed input
  obtain ⟨_,run,res⟩ := Body.scalar (p := p) ready form limits distinct small
  exact ⟨d,_,path.trans run,res⟩

theorem vector_layout (parsed : NamedVector.Parsed xs q) (input : At s.mem 524288 (xs ++ [0]))
    (limits : ∀ c ∈ q.body, c.Safe) (distinct : (NamedVector.labels q.body).Nodup)
    (small : q.count < 16384) :
    ∃ d t, Run B.entry s B.finish t ∧ Wire.VectorReady d q t := by
  obtain ⟨d,_,_,path,ready,form⟩ := prepare_vector_parsed parsed input
  obtain ⟨_,run,res⟩ := Body.vector (p := q) ready form limits distinct small
  exact ⟨d,_,path.trans run,res⟩

theorem compile_scalar (src : NamedControl.Admitted xs p) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.halt t ∧ Emit.Finished [] (sysA p.code) p.code t := by
  obtain ⟨_,_,path,ready⟩ := scalar_layout src.1 input src.valid.limits src.valid.distinct src.valid.room
  obtain ⟨_,run,res⟩ := Emit.scalar_finished src ready
  exact ⟨_,path.trans run,res⟩

theorem compile_vector (src : NamedVector.Admitted xs q) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.halt t ∧ Emit.Finished q.records q.text (Simd.Relocation.reserve q.image) t := by
  obtain ⟨_,_,path,ready⟩ := vector_layout src.parsed input src.checked.limits src.checked.distinct
    (NamedVector.lower_iff.mp src.lowered).2.1
  obtain ⟨_,run,res⟩ := Emit.vector_finished src ready
  exact ⟨_,path.trans run,res⟩

/-- Missing scalar labels or decimal overflow leave an exact prefix,
not a published partial stream. -/
theorem scalar_late (parsed : NamedControl.Parsed xs p) (input : At s.mem 524288 (xs ++ [0]))
    (limits : ∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16)
    (distinct : (NamedControl.labels p.body).Nodup) (body : 0 < NamedControl.size p.body)
    (small : NamedControl.size p.body < 16384)
    (bad : (∃ x ∈ NamedControl.references p.body, x ∉ NamedControl.labels p.body) ∨
      Resource.maxText < (sysA p.code).length) :
    ∃ t, Run B.entry s B.halt t ∧ Emit.Live []
      ((Emit.requested (NamedControl.fields p.body) (NamedControl.target p.body) (Wire.scalar p)).take 131072) t := by
  obtain ⟨_,_,path,ready⟩ := scalar_layout parsed input limits distinct small
  obtain ⟨_,run,res⟩ := Emit.scalar_late parsed.2.1.2.2.1 limits body small bad ready
  exact ⟨_,path.trans run,res⟩

theorem vector_late (parsed : NamedVector.Parsed xs q) (input : At s.mem 524288 (xs ++ [0]))
    (ok : NamedVector.Ready q) (small : q.count < 16384)
    (bad : (∃ x ∈ NamedVector.references q.body, x ∉ NamedVector.labels q.body) ∨
      Resource.maxText < q.text.length) :
    ∃ t, Run B.entry s B.halt t ∧ Emit.Live q.records
      ((Emit.requested (NamedControl.fields q.layout) q.target (Wire.vector q)).take 131072) t := by
  obtain ⟨_,_,path,ready⟩ := vector_layout parsed input ok.limits ok.distinct small
  obtain ⟨_,run,res⟩ := Emit.vector_late ok small bad ready
  exact ⟨_,path.trans run,res⟩

theorem vector_status (hit : NamedVector.reached xs = some q) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.halt t ∧ (t.mem 524285,t.mem 524287) = NamedVector.status xs := by
  obtain ⟨parsed,ok,small⟩ := NamedVector.reached_iff.mp hit
  obtain ⟨_,_,path,ready⟩ := vector_layout parsed input ok.limits ok.distinct small
  obtain ⟨_,run,res⟩ := Emit.vector_status hit ready
  exact ⟨_,path.trans run,res⟩

end FormLang.Stage2.RegisterGuest
