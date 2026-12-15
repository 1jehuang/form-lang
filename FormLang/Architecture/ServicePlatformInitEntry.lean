import FormLang.Architecture.ServicePlatformCall

/-! The loader fields needed after startup exclude page tables and reservation writes. -/
namespace FormLang.Architecture.ServicePlatformInitEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootPair ServiceHandoff Guest

def Protected (a : Nat) :=
  (0x107000 ≤ a ∧ a < 0x108000) ∨ (0x109000 ≤ a ∧ a < 0x10cf08) ∨
  (0x10cf50 ≤ a ∧ a < 0x10d000) ∨ (0x111000 ≤ a ∧ a < 0x112000) ∨
  (0x113000 ≤ a ∧ a < 0x117000)

theorem frame_false : BootInterrupt.frame false = 0x10cf50 := by decide

variable {initial ram : Bytes}

private theorem cold (h : ServicePlatform.Handoff initial ram) (a : Nat)
    (lo : 0x101000 ≤ a) (hi : a+8 ≤ 0x117000) :
    word ram a = BootCacheWalk.byteImageMem staged a := by
  have eq := ServiceLoader.cold staged_receipt ram a lo hi
  rw [ServicePlatform.reload h] at eq
  exact eq

theorem gas (h : ServicePlatform.Handoff initial ram) (i : Bool) :
    word ram (8*(Sys.KBootQuota.data i+2)) = 1 := by
  rw [cold h _ (by cases i <;> decide) (by cases i <;> decide)]
  change Sys.KBootQuota.gas staged i = 1
  have cert := (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted Backend.X64StagedRun.admission).1).1
  rw [Sys.KBootQuota.gas_word, (ServiceCertificate.inputs cert _).gas]
  cases i
  · exact Backend.X64StagedRun.lengths.1
  · exact Backend.X64StagedRun.lengths.2

theorem handoff {z : XSt} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, Protected a → z.m.mem a = word ram a) :
    ServiceEntry.Ready staged z.m.mem ∧ (∀ i, z.m.mem (8*slot i) = token i) ∧
    ∀ i, BootRestore.Retained i (ServiceLoader.state staged ram) z := by
  have field (a : Nat) (p : Protected a) (hi : a+8 ≤ 0x117000) :
      z.m.mem a = BootCacheWalk.byteImageMem staged a :=
    (same a p).trans (cold h a (by unfold Protected at p; omega) hi)
  have live (i : Bool) : z.m.mem (8*slot i) = token i := by
    rw [field _ (by cases i <;> unfold Protected <;> decide) (by cases i <;> decide)]
    exact (PairedImage.initialization Backend.X64ShippedPaired.staged_paired (fun _ => 0)).1 i
  refine ⟨⟨?_, ?_, live true⟩, live, ?_⟩
  · intro i j hj
    have addr : Placement.dataPA (jobId i) = 0x107000 ∨
        Placement.dataPA (jobId i) = 0x111000 := by cases i <;> decide
    exact field _ (by unfold Protected; omega) (by omega)
  · intro i d hd
    have addr : token i = 0x109000 ∨ token i = 0x113000 := by cases i <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    exact field _ (by unfold Protected; omega) (by omega)
  · intro i k hk
    have addr : BootInterrupt.frame i = 0x10cf50 ∨ BootInterrupt.frame i = 0x116f50 := by
      cases i <;> decide
    change z.m.mem _ = word (ServiceLoader.load staged ram) _
    rw [ServicePlatform.reload h]
    exact same _ (by unfold Protected; omega)

end FormLang.Architecture.ServicePlatformInitEntry
