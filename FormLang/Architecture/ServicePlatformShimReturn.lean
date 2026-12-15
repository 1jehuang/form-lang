import FormLang.Architecture.ServicePlatformShimWarm

/-! Paired wrapper execution to RET and projected word stores, without INT delivery. -/
namespace FormLang.Architecture.ServicePlatformShimReturn
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedPolicy
open Backend.X64ShippedPaired (staged_paired)
open Sys Sys.KBootPages Guest.Low.Wrapper

def publish (z : XSt) := Guest.Exit.publish (exec1 .ret z)

def answer (t : Tenant) : Nat := match t with
  | .a => 42
  | .b => 255

def other (t : Tenant) : Tenant := peer t

structure Published (x z : XSt) (n : Nat) (t : Tenant := .a) : Prop where
  path : XSteps Invoke.program 0 x Guest.Low.Wrapper.exitPC z n
  post : Guest.Low.Wrapper.Post staged t (ServiceCertificate.job staged t) x z n
  ret : Guest.Low.Wrapper.address t z = 0x200039
  ok : (publish z).m.mem (Placement.dataPA t) = 1
  value : (publish z).m.mem (Placement.dataPA t + 8) = answer t
  result : Guest.Call.result t (publish z) = .result (UInt8.ofNat (answer t))
  peer : ∀ j, privateByte (other t) j → (publish z).m.mem j = x.m.mem j

theorem execute_at (t : Tenant) {x} (e : Guest.Low.Wrapper.Entry staged t (ServiceCertificate.job staged t) x)
    (wr : Guest.Exit.Writable t x.m) (ptr : x.r 12 = Placement.dataVA t)
    (ra : x.m.mem (Guest.Shim.slotPA t) = 0x200039) : ∃ z n, Published x z n t := by
  have cert := staged_certificate staged_paired staged_receipt
  obtain ⟨z,n,path,p⟩ := Guest.Low.Wrapper.execute (ServiceCertificate.inputs cert t) e
  have w : Guest.Exit.Writable t z.m := by
    have s := p.stable
    simpa only [Guest.Exit.Writable, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap,
      s.ac, s.pkru] using wr
  have ptr' : (exec1 .ret z).r 12 = Placement.dataVA t := (p.restored 12 (by decide)).trans ptr
  obtain ⟨ok,val,_⟩ := Guest.Exit.output (x := exec1 .ret z) w ptr'
  have ans := p.answer
  have expected : ServiceCertificate.answer staged t = some (UInt8.ofNat (answer t)) := by
    cases t
    · exact staged_answers.1
    · exact staged_answers.2
  rw [← ServiceCertificate.answer, expected] at ans
  have regs : z.r 0 = 1 ∧ z.r 2 = answer t := by
    rcases p.canonical with ⟨h,_⟩ | ⟨h,lt⟩
    · simp [response,h] at ans
    · simp [response,h] at ans
      have eq := congrArg UInt8.toNat ans
      have bound : answer t < 256 := by cases t <;> decide
      rw [UInt8.toNat_ofNat_of_lt' bound] at eq
      exact ⟨h,(UInt8.toNat_ofNat_of_lt' lt).symm.trans eq⟩
  refine ⟨z,n,path,p,?_,ok.trans regs.1,val.trans regs.2,?_,?_⟩
  · rw [p.intact,address,show stackPA t top = Guest.Shim.slotPA t from rfl,ra]; rfl
  · unfold Guest.Call.result publish
    rw [ok,val]; exact ans
  · intro j hj
    have outside : Outside t j := by
      cases t <;> simp [other,peer,Outside,stackPA,top,pageVA,privateByte,root] at hj ⊢ <;> omega
    exact (Guest.Exit.peer_frame (x := exec1 .ret z) w ptr' j hj).trans (p.outside j outside)

theorem execute {x} (e : Guest.Low.Wrapper.Entry staged .a (ServiceCertificate.job staged .a) x)
    (wr : Guest.Exit.Writable .a x.m) (ptr : x.r 12 = Placement.dataVA .a)
    (ra : x.m.mem (Guest.Shim.slotPA .a) = 0x200039) : ∃ z n, Published x z n :=
  execute_at .a e wr ptr ra

#print axioms execute_at
#print axioms execute
end FormLang.Architecture.ServicePlatformShimReturn
