import FormLang.Stage2.SimdGuestTables
import FormLang.Stage2.SimdGuestRecord
import FormLang.Stage2.SimdGuestPatch
import FormLang.Stage2.SimdGuestScalar
import FormLang.Stage2.SimdGuestFinish

/-! The complete **source** path for an admitted reservation. No caller-
supplied success result, loop invariant, trace, or bound on scratch data. -/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost

variable {p : List Row} {raw : List Nat} {s : St} {rows : List (List Nat)}

theorem run_frame (h : Input p raw) (hit : compact p = some rows)
    (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.halt t ∧ LowFrame s.mem t.mem ∧ Published rows (patched p raw) t.mem := by
  obtain ⟨u,init,start,prepared⟩ := startup_frame h data
  obtain ⟨v,loop,done,frame⟩ := records_frame vector scalar h prepared
  obtain ⟨t,last,post,result⟩ := finish_frame h hit done
  have keep : LowFrame u.mem v.mem := by
    intro a hi _
    exact frame a (.inl (by unfold bodyBase imageBase; omega)) (.inl (by omega)) (.inl (by omega))
  exact ⟨t,init.trans (loop.trans last),start.trans (keep.trans post),result⟩

theorem run (h : Input p raw) (hit : compact p = some rows)
    (data : At s.mem 8500000 (reservation p raw)) :
    ∃ t, Run B.entry s B.halt t ∧ Published rows (patched p raw) t.mem := by
  obtain ⟨_,path,_,result⟩ := run_frame h hit data
  exact ⟨_,path,result⟩

/-- `compact` is not an extra acceptance assumption. It fixes the names
of the rows the caller receives. The same rows are returned by `runWords`. -/
theorem execute (h : Input p raw) (data : At s.mem 8500000 (reservation p raw)) :
    ∃ rows t, runWords (reservation p raw) = some (rows,patched p raw) ∧
      Run B.entry s B.halt t ∧ Published rows (patched p raw) t.mem := by
  have admitted := admit_iff.mpr ⟨h.valid,h.fields,rfl,rfl,h.capacity⟩
  obtain ⟨rows,hit⟩ := Option.isSome_iff_exists.mp ((compact_iff_edges admitted).mpr h.edges)
  obtain ⟨t,path,pub⟩ := run h hit data
  exact ⟨rows,t,by rw [reservation,runWords_exact h.valid h.fields h.capacity h.scalar,hit]; rfl,
    path,pub⟩

theorem form_run {initial : Isa.MSt} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (h : Input p raw)
    (hit : compact p = some rows) (data : At initial.mem 8500000 (reservation p raw)) :
    ∃ t c, Isa.Steps code 0 initial code.length t c ∧ Published rows (patched p raw) t.mem := by
  obtain ⟨_,⟨c,path⟩,pub⟩ := run (s := NamedScalar.view 22 initial) h hit data
  obtain ⟨t,steps,rfl⟩ := NamedControl.lower_correct lower path
  exact ⟨t,c,steps,pub⟩

end FormLang.Stage2.SimdGuest
