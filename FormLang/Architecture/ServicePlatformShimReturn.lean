import FormLang.Architecture.ServicePlatformShimWarm

/-! Paired wrapper execution to RET and projected word stores, without INT delivery. -/
namespace FormLang.Architecture.ServicePlatformShimReturn
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedPolicy
open Backend.X64ShippedPaired (staged_paired)
open Sys Sys.KBootPages Guest.Low.Wrapper

def publish (z : XSt) := Guest.Exit.publish (exec1 .ret z)

structure Published (x z : XSt) (n : Nat) : Prop where
  path : XSteps Invoke.program 0 x Guest.Low.Wrapper.exitPC z n
  post : Guest.Low.Wrapper.Post staged .a (ServiceCertificate.job staged .a) x z n
  ret : Guest.Low.Wrapper.address .a z = 0x200039
  ok : (publish z).m.mem (Placement.dataPA .a) = 1
  value : (publish z).m.mem (Placement.dataPA .a + 8) = 42
  result : Guest.Call.result .a (publish z) = .result 42
  peer : ∀ j, privateByte .b j → (publish z).m.mem j = x.m.mem j

theorem execute {x} (e : Guest.Low.Wrapper.Entry staged .a (ServiceCertificate.job staged .a) x)
    (wr : Guest.Exit.Writable .a x.m) (ptr : x.r 12 = Placement.dataVA .a)
    (ra : x.m.mem (Guest.Shim.slotPA .a) = 0x200039) : ∃ z n, Published x z n := by
  have cert := staged_certificate staged_paired staged_receipt
  obtain ⟨z,n,path,p⟩ := Guest.Low.Wrapper.execute (ServiceCertificate.inputs cert .a) e
  have w : Guest.Exit.Writable .a z.m := by
    have s := p.stable
    simpa only [Guest.Exit.Writable, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap,
      s.ac, s.pkru] using wr
  have ptr' : (exec1 .ret z).r 12 = Placement.dataVA .a := (p.restored 12 (by decide)).trans ptr
  obtain ⟨ok,val,_⟩ := Guest.Exit.output (x := exec1 .ret z) w ptr'
  have ans := p.answer
  rw [← ServiceCertificate.answer, staged_answers.1] at ans
  have regs : z.r 0 = 1 ∧ z.r 2 = 42 := by
    rcases p.canonical with ⟨h,_⟩ | ⟨h,lt⟩
    · simp [response,h] at ans
    · simp [response,h] at ans
      have eq := congrArg UInt8.toNat ans
      exact ⟨h,(UInt8.toNat_ofNat_of_lt' lt).symm.trans eq⟩
  refine ⟨z,n,path,p,?_,ok.trans regs.1,val.trans regs.2,?_,?_⟩
  · rw [p.intact,address,show stackPA .a top = Guest.Shim.slotPA .a from rfl,ra]; rfl
  · unfold Guest.Call.result publish
    rw [ok,val]; exact ans
  · intro j hj
    have outside : Outside .a j := by
      simp [Outside,stackPA,top,pageVA,privateByte,root] at hj ⊢ <;> omega
    exact (Guest.Exit.peer_frame (x := exec1 .ret z) w ptr' j hj).trans (p.outside j outside)

#print axioms execute
end FormLang.Architecture.ServicePlatformShimReturn
