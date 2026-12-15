import FormLang.Architecture.ServicePlatform

/-! Generated SERVICE procedures in post-DMA physical memory. This binds
compiler output to bytes, not to an execution of the native code. -/
namespace FormLang.Architecture.ServicePlatformCode
open Isa Sys ServiceKernel Backend.X64ShippedAccept
open PairedProcedures (Role offset)

/-- Translate the file offset through the corresponding executable PT_LOAD. -/
def physical (r : Role) : Nat :=
  if offset r < 0x18000 then 0x100000 + (offset r - 0x1000)
  else if offset r < 0x19000 then 0x117000 + (offset r - 0x18000)
  else 0x200000 + (offset r - 0x19000)

private def fits (off n : Nat) : Prop :=
  (0x1000 ≤ off ∧ off+n ≤ 0x1db4) ∨ (0x18000 ≤ off ∧ off+n ≤ 0x18c39) ∨
  (0x19000 ≤ off ∧ off+n ≤ 0x191c2)

-- Reduce only the nine expected encoder outputs. Registration gives file
-- equality but no segment bounds, and the accounting encodings depend on
-- both tenant and operation. The byte proof below never reruns the encoder.
private theorem segment (r : Role) {text : ByteArray}
    (emit : PairedProcedures.emit r = .ok text) : fits (offset r) text.size := by
  have check (s : Role) : fits (offset s) (match PairedProcedures.expected s with
      | .ok t => t.size | .error _ => 0) := by
    unfold fits
    cases s with
    | account i op => cases i <;> cases op <;> decide +kernel
    | _ => decide +kernel
  rw [PairedProcedures.exact_bytes] at emit
  simpa only [emit] using check r

theorem loaded {initial ram : BootByteWalk.Bytes} (h : ServicePlatform.Handoff initial ram)
    (r : Role) {text : ByteArray} (emit : PairedProcedures.emit r = .ok text)
    (file : staged.extract (offset r) (offset r + text.size) = text) :
    ServiceLoader.block ram (physical r) text.size = text.data.toList := by
  have bounds := segment r emit
  unfold fits at bounds
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Backend.X64.Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  refine (ServiceLoader.block_eq (b := staged) (off := offset r) (by omega) ?_).trans
    (congrArg (fun t : ByteArray => t.data.toList) file)
  intro j hj
  have step := ServiceLoader.byte staged_receipt ram (physical r+j)
  rw [ServicePlatform.reload h] at step
  rw [step]
  unfold physical
  rcases bounds with low | mid | high <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    exact congrArg (fun i : Nat => staged[i]?.getD 0) (by omega)

def Bound (ram : BootByteWalk.Bytes) (a : ServiceKernel.Action 2) : Prop :=
  ∃ r ∈ PairedProcedures.roles, pairedAction r = a ∧
    compile (gen (program (by decide) a)) = PairedProcedures.code r ∧
    ∃ text, PairedProcedures.emit r = .ok text ∧ text.size ≠ 0 ∧
      staged.extract (offset r) (offset r + text.size) = text ∧
      ServiceLoader.block ram (physical r) text.size = text.data.toList

theorem linked {initial ram : BootByteWalk.Bytes} (h : ServicePlatform.Handoff initial ram)
    (a : ServiceKernel.Action 2) : Bound ram a := by
  obtain ⟨r,mem,act,code,text,emit,nz,file⟩ :=
    (ServiceKernel.admitted Backend.X64StagedRun.admission).1 a
  exact ⟨r,mem,act,code,text,emit,nz,file,loaded h r emit file⟩

end FormLang.Architecture.ServicePlatformCode
