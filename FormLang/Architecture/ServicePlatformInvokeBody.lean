import FormLang.Architecture.ServicePlatformInvokePath
import FormLang.Architecture.ServicePlatformInvokeCuts
import FormLang.Architecture.ServicePlatformInvokeEntry
import FormLang.Architecture.ServicePlatformInvokeLeave
import FormLang.Architecture.ServicePlatformInvokeExit

/-! Both invocations use the same machine and the same prefix argument. The
source is the previously saved context, not a newly constructed request. -/
namespace FormLang.Architecture.ServicePlatformInvokeBody
open Backend.X64 Backend.X64ShippedAccept Sys.KBootPages
open BootByteWalk (Bytes word)
open Guest.Fetch (rip)
open ServicePlatformInvokeStep (Live Keeps run leave fetch)
open ServicePlatformShimReturn (Published publish)
open ServicePlatformInvokePost (postAt)
open ServicePlatformInvokeExitData (leaf)

variable {t : Tenant} {n : Nat} {b m : Bytes} {z y src : XSt}

private theorem input (t : Tenant) : PairedService.Input staged t (ServiceCertificate.job staged t) :=
  ServiceCertificate.inputs (Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired staged_receipt) t

structure Body (t : Tenant) (n : Nat) (src z y : XSt) (b m : Bytes) : Prop where
  body : run n 0x200050 z b = some (rip Guest.Low.Wrapper.exitPC,y,m)
  live : Live y m t
  keeps : Keeps b m t
  slots : ∀ j (hj : j < saved.length),
    word m (Guest.Shim.slotPA t - 8*(j+1)) = src.r saved[j]
  ret : leave (rip Guest.Low.Wrapper.exitPC) y m = some (0x200039,exec1 .ret y,m)
  ordered : ServicePlatformInvokeExit.Ordered (exec1 .ret y) m t
  words : ∀ a, a%8 = 0 → a ≠ leaf t → word (postAt t m) a = (publish y).m.mem a

private theorem slots (e : Guest.Low.Wrapper.Entry staged t (ServiceCertificate.job staged t) z)
    (p : Published z y n t) (h : Live y m t) (origin : ∀ i, i ∈ saved → z.r i = src.r i)
    (j : Nat) (hj : j < saved.length) :
    word m (Guest.Shim.slotPA t - 8*(j+1)) = src.r saved[j] := by
  have s := Guest.Low.Wrapper.slots (input t) e p.path j hj
  have addr : Guest.Low.Wrapper.stackPA t (Guest.Low.Wrapper.top - 8*(j+1)) =
      Guest.Shim.slotPA t - 8*(j+1) := by
    change j < 6 at hj
    change (root t + 5)*4096 + (0x204ff8 - 8*(j+1) - 0x204000) = _
    unfold Guest.Shim.slotPA
    omega
  rw [addr] at s
  rw [h.words _ (by unfold Guest.Shim.slotPA; omega),s]
  exact origin _ (List.getElem_mem hj)

theorem trace (e : Guest.Low.Wrapper.Entry staged t (ServiceCertificate.job staged t) z)
    (p : Published z y n t) (live : Live z b t) (r : Guest.RetAccess.Return t y)
    (wr : Guest.Exit.Writable t z.m) (ptr : z.r 12 = Placement.dataVA t)
    (origin : ∀ i, i ∈ saved → z.r i = src.r i) : ∃ m, Body t n src z y b m := by
  obtain ⟨m,body,last,keep,_⟩ := ServicePlatformInvokePath.every_prefix (input t) e live p.path
  obtain ⟨ret,rest⟩ := ServicePlatformInvokeLeave.ret last r
  obtain ⟨w,q,ok,val⟩ := ServicePlatformInvokeRegs.sources_at t p wr ptr
  exact ⟨m,body,last,keep,slots e p last origin,ret,
    ServicePlatformInvokeExit.ordered_at t rest q ok val,
    ServicePlatformInvokeExit.agree_at t rest w q ok val⟩

theorem run_add (k l pc : Nat) (x : XSt) (m : Bytes) :
    run (k+l) pc x m = (run k pc x m).bind (fun (q,y,b) => run l q y b) := by
  induction k generalizing pc x m with
  | zero => rw [Nat.zero_add, run]; rfl
  | succ k ih =>
    rw [Nat.succ_add,run,run]
    cases h : ServicePlatformInvokeStep.step pc x m with
    | none => rfl
    | some v =>
      obtain ⟨q,y,b⟩ := v
      exact ih q y b

/-- Every cut uses exactly the same final state and memory as the uninterrupted run. -/
theorem cut (e : Guest.Low.Wrapper.Entry staged t (ServiceCertificate.job staged t) z)
    (p : Published z y n t) (start : Live z b t)
    (body : run n 0x200050 z b = some (rip Guest.Low.Wrapper.exitPC,y,m))
    (k : Nat) (le : k ≤ n) :
    ∃ j u w i, XSteps Invoke.program 0 z j u k ∧
      run k 0x200050 z b = some (rip j,u,w) ∧ Live u w t ∧ Keeps b w t ∧
      fetchX Invoke.program j = some i ∧
      fetch (rip j) u w = some (withRel (relAt Invoke.program j.toNat i) i,blen i,w) ∧
      (k < n → i ≠ .ret) ∧ run (n-k) (rip j) u w = some (rip Guest.Low.Wrapper.exitPC,y,m) := by
  obtain ⟨j,u,path,_⟩ := ServicePlatformInvokeCuts.split p.path le
  obtain ⟨w,run₁,h,keep,i,f,read⟩ := ServicePlatformInvokePath.every_prefix (input t) e start path
  refine ⟨j,u,w,i,path,run₁,h,keep,f,read,?_,?_⟩
  · intro lt
    obtain ⟨_,_,f',_,ne⟩ := ServicePlatformInvokeCuts.before p.path path lt
    exact (Option.some.inj (f'.symm.trans f)) ▸ ne
  · have eq := run_add k (n-k) 0x200050 z b
    rw [Nat.add_sub_of_le le,body,run₁] at eq
    exact eq.symm

#print axioms trace
#print axioms run_add
#print axioms cut
end FormLang.Architecture.ServicePlatformInvokeBody
