import FormLang.Stage2.ModuleGuest

/-! The refusal counterpart of `Native.steps`. The address, return and
diagnostic come from one execution of the verified slot, not from a
candidate reply. `Rejected.verified` obtains safety from the entry ABI. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs (Cells)
open LinuxExec (Entry State Steps Window returnIP)
open LinuxSeed (verify address imageBase)

variable {bs : Artifact.Bytes} {w : Window} {x : State}
  {imp root : Cells} {code count : Nat}

theorem Rejected.fetched (bad : Rejected imp root code count) (ok : verify bs = true)
    (entry : Entry w x) (input : Input imp root (named w x)) :
    ∃ y start n, address bs 16 = some (imageBase + start) ∧
      Steps bs w.env start x returnIP y n ∧ NativeDiagnostic bs w x y code count := by
  obtain ⟨y,done⟩ := bad.verified ok entry input
  obtain ⟨_,call,_⟩ := done.fetched
  obtain ⟨a,k,_,_,addr,_,_,steps,_⟩ := call.execution
  exact ⟨y,a,k+1,addr,steps,done⟩

theorem Rejected.range (bad : Rejected imp root code count) : 1 ≤ code ∧ code ≤ 5 := by
  cases bad <;> decide

/-- These source cases exclude a successful plan for the very same files. -/
theorem Rejected.no_gate_plan {files : ProofGate.Files} (bad : Rejected imp root code count)
    (res : ProofImports.Resolved true files imp root) : ProofGate.plan true files = none := by
  rw [ProofGate.plan,ProofImports.resolve_iff.mpr res]
  exact bad.no_plan

end FormLang.Stage2.ModuleGuest
