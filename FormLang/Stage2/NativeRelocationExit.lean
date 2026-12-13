import FormLang.Stage2.NativeSelfHosting
import FormLang.Stage2.NativePassFrame
import FormLang.Stage2.NativeFailureSafe

/-! No valid-target or successful reference relocation assumption. The dispatch
must accept each record. Even if relocation rejects after patching a prefix,
all its writes stay outside the ELF shell and the publisher cannot commit. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 SafeLink SelfHost

theorem relocation_exit {p : Stmt} {s : MSt} (ready : Ready p s)
    (valid : ∀ i ∈ compile p, NativePass.Admitted i)
    (fits : (compile p).length ≤ NativePass.maxRecords)
    (small : ∀ w ∈ assemble (compile p), w < 2^64) :
    ∃ a t, Block (Sys.gen (NativePass.pass NativeLiteral.emit)) (save s) a ∧
      NativePass.RelocationReady (compile p) a ∧
      Run (Sys.gen NativeBranch.codegen (nextBase (NativePass.pass NativeLiteral.emit) 16)) a t ∧
      t.mem (NativeElf.base-1) = 0 ∧
      (t.regs 12 ≠ 0 → Block body s t ∧
        ∀ size prior stage r, NativePublication.finish t.mem size prior stage r = (false,prior)) := by
  obtain ⟨input,len⟩ := save_input ready
  have ordinaryRun := NativePass.pass_safe NativeLiteral.emit_safe NativeRuntime.dispatch_safe
    NativeRuntime.read_safe _ valid fits (save s) input len
  obtain ⟨a,first,prepared⟩ := NativePass.linked_pass valid fits input len ordinaryRun
  obtain ⟨_,_,trace⟩ := first.whole
  obtain ⟨u,_,ref,_,mem⟩ := NativePass.pass_correct _ valid fits (save s) input len
  have same := (Steps.det (fetch_end _) ref trace.toSteps).1
  subst u
  have gap : GapFrame (save s) a := by
    intro k lo hi; rw [mem,NativePass.image_gap fits _ k lo hi]
  have fields : ∀ k, OUT ≤ k → k < OUT + 4*(compile p).length → a.mem k < W := by
    intro k lo hi
    have index : k-OUT < (assemble (compile p)).length := by rw [assemble_length]; omega
    have read := prepared.input _ index
    rw [Nat.add_sub_of_le lo] at read
    rw [read]; exact small _ (List.getElem_mem _)
  obtain ⟨t,second,frame⟩ := NativeReloc.codegen_frame
    (nextBase (NativePass.pass NativeLiteral.emit) 16) prepared fits fields
  have clear : t.mem (NativeElf.base-1) = 0 := by
    rw [frame _ (by decide),gap (NativeElf.base-1) NativePass.layout.2.1 (by decide)]
    exact ready.2.2
  refine ⟨a,t,first,prepared,second,clear,?_⟩
  intro nz
  have failure : NativeFailure s t :=
    ⟨a,first,gap,.inr ⟨prepared.status,second.block,nz,fun k _ hi => frame k hi⟩⟩
  refine ⟨?_,?_⟩
  · rw [body_eq]; exact (failure.skip_package NativeElf.package).1
  · intro size prior stage r
    rw [NativePublication.finish,ite_eq_right]
    intro ok
    have pos := ok.2.1; rw [clear] at pos
    exact Nat.not_lt_zero _ pos

end FormLang.Stage2.NativeBootstrap
