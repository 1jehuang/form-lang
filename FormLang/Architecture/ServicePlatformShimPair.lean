import FormLang.Architecture.ServicePlatformShimPrice

namespace FormLang.Architecture.ServicePlatformShimPair
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedPolicy Guest Low.Wrapper
open Backend.X64ShippedPaired (staged_paired)
open ServiceCertificate (job)
open ServiceHandoff (jobId)

private theorem warm {i irq} (e : ServiceRetirement.ExitAt staged i irq) :
    Entry staged (jobId i) (job staged (jobId i)) e.y ∧
    Exit.Writable (jobId i) e.y.m ∧ e.y.r 12 = Placement.dataVA (jobId i) ∧
    e.y.m.mem (Shim.slotPA (jobId i)) = 0x200039 := by
  have cert := staged_certificate staged_paired staged_receipt
  obtain ⟨v,run,p⟩ := Shim.stage (ServiceCertificate.inputs cert (jobId i)) staged_shim
    e.start.ready e.start.ptr e.start.rsp
  have eq := ServiceHandoff.deterministic run e.shim
  subst v
  have s := p.stable
  refine ⟨⟨p.entry.hit,?_,p.stack,p.direction,p.arg,p.ptr,p.len,p.gas,p.fit,p.entry.payload⟩,
    ?_,(p.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.start.ptr,p.ret⟩
  · simpa only [StackHit,X86.pcid,X86.allowed,s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru] using e.start.stack
  · simpa only [Exit.Writable,X86.pcid,X86.allowed,s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru] using e.start.write

private theorem published {i irq} (e : ServiceRetirement.ExitAt staged i irq) :
    e.n = ServicePlatformShimPrice.count (jobId i) ∧
    ServicePlatformShimReturn.Published e.y e.z (ServicePlatformShimPrice.count (jobId i)) (jobId i) := by
  obtain ⟨a,wr,ptr,ra⟩ := warm e
  have price := ServicePlatformShimPrice.price_at (jobId i) a e.path
  obtain ⟨z,n,pub⟩ := ServicePlatformShimReturn.execute_at (jobId i) a wr ptr ra
  obtain ⟨ez,en⟩ := ret_det terminal pub.path e.path
  rw [ez,en,price] at pub
  exact ⟨price,pub⟩

variable {B lsr} (p : ServiceRun.Pair staged B lsr)

/-- Publication and wrapper lengths for the actual two lanes, excluding RET. -/
theorem pair : p.a.guest.n = 60 ∧ p.d.guest.n = 62 ∧
    ServicePlatformShimReturn.Published p.a.guest.y p.a.guest.z 60 := by
  obtain ⟨first,pub⟩ := published p.a.guest
  exact ⟨first,(published p.d.guest).1,pub⟩

/-- Publication on the paired run's actual B path, excluding RET. -/
theorem second : ServicePlatformShimReturn.Published p.d.guest.y p.d.guest.z 62 .b :=
  (published p.d.guest).2

/-- Counted service instructions, not whole boot instructions or hardware cycles. -/
theorem cost : p.counted = 22757 + (p.a.m + p.d.m) ∧
    p.counted ≤ 22757 + 2 * BootSerialReturn.rowBound B := by
  obtain ⟨a,d,_⟩ := pair p
  have post := ServiceRun.outcome (staged_service staged_paired staged_receipt) staged_exit p
  rw [ServiceRun.Pair.counted,a,d,post.dispatchA,post.dispatchB]
  have first := p.a.bound
  have second := p.d.bound
  omega

#print axioms pair
#print axioms second
#print axioms cost
end FormLang.Architecture.ServicePlatformShimPair
