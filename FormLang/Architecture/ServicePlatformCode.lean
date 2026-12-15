import FormLang.Architecture.ServicePlatformBlocks
import FormLang.Architecture.ServicePlatformSnapshot

/-! Generated SERVICE procedures in post-DMA physical memory. This binds
compiler output to bytes, not to an execution of the native code. -/
namespace FormLang.Architecture.ServicePlatformCode
open Isa Sys ServiceKernel Backend.X64ShippedAccept
open ServicePlatformBlocks (fits segment)
open PairedProcedures (Role offset)

private def address (off : Nat) : Nat :=
  if off < 0x18000 then 0x100000 + (off - 0x1000)
  else if off < 0x19000 then 0x117000 + (off - 0x18000)
  else 0x200000 + (off - 0x19000)

private theorem byteAddress {off n j : Nat} (bounds : fits off n) (hj : j < n) :
    ServicePlatformSnapshot.Window (off + j) (off + j + 1) ∧
    address off + j = ServicePlatformSnapshot.physical (off + j) := by
  unfold fits at bounds
  constructor
  · unfold ServicePlatformSnapshot.Window
    omega
  · unfold address ServicePlatformSnapshot.physical
    rcases bounds with low | mid | high <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> omega

/-- Translate the file offset through the corresponding executable PT_LOAD. -/
def physical (r : Role) : Nat := address (offset r)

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
  obtain ⟨window, eq⟩ := byteAddress bounds hj
  unfold physical
  rw [eq]
  exact ServicePlatformSnapshot.loaded h (offset r + j) window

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
