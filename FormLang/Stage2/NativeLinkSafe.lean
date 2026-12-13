import FormLang.Stage2.SafeTrampoline
import FormLang.Stage2.NativePassProof

namespace FormLang.Stage2.NativePass
open Isa SafeLink SelfHost Backend.Rv64

private theorem replace_loop (b : Stmt) : Replace (wrap (.whilenz 10 b)) (wrap (tramp b)) := by
  unfold wrap wrapAt
  iterate 9 (apply Replace.seq (Replace.same _))
  refine Replace.branch ?_ (Replace.same _)
  refine Replace.seq ?_ (Replace.same _)
  exact Replace.far rfl

/-- Convert the structural loop execution to the exact linked code. Determinism
identifies the final RAM with the existing reference layout proof. -/
theorem linked_pass {C : List Instr} {s : MSt} (ok : ∀ i ∈ C, Admitted i)
    (fits : C.length ≤ maxRecords) (input : At s.mem OUT (assemble C))
    (len : s.mem (OUT-1) = OUT + 4*C.length)
    (safe : ∃ t, Run (wrap (.whilenz 10 body)) s t) :
    ∃ t, Block (Sys.gen (pass NativeLiteral.emit)) s t ∧ RelocationReady C t := by
  obtain ⟨t,r⟩ := safe
  have linked : Block (Sys.gen (pass NativeLiteral.emit)) s t := by
    rw [generated]; exact replace_loop body r
  obtain ⟨_,_,trace⟩ := linked.whole
  obtain ⟨u,_,ref,post,_⟩ := pass_correct _ ok fits s input len
  have same := (Steps.det (fetch_end _) ref trace.toSteps).1
  exact ⟨t,linked,same ▸ post⟩

end FormLang.Stage2.NativePass
