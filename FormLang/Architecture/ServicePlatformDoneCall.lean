import FormLang.Architecture.ServicePlatformDoneLive
import FormLang.Architecture.ServicePlatformDoneLift

/-! A real CALL and RET for one banner byte. All putc fetches come from
post-CALL memory. Only the stack return word may differ on re-entry. -/
namespace FormLang.Architecture.ServicePlatformDoneCall
open Backend.X64 BootSerialReturn ServicePlatformDoneStep ServicePlatformDoneLive
open ServicePlatformInitBytes (byte)
open ServicePlatformFinalText (Linked)
open ServicePortLog (writes)
open ServicePlatformPortOrder (Ordered)

variable {s t : S} {B : Nat} {lsr : Nat → Nat}

private structure Issued (s t : S) : Prop where
  pc : t.pc = 0x101031
  ra : t.x.m.mem (t.x.r RSP) = 0x101064
  sp : t.x.r RSP = BootWrapped.stack true
  df : t.x.df = false
  hit : Dispatch.Low.Hit t.x.m (BootWrapped.stack true) true
  si : t.x.r 6 = s.x.r 6
  bx : t.x.r 3 = s.x.r 3
  value : al t.x = al s.x
  log : t.log = s.log
  reads : t.reads = s.reads
  frame : Off s t

private theorem issue (lsr : Nat → Nat) (h : Live s) (pc : s.pc = 0x10105f) :
    ∃ t, Path lsr s t 1 ∧ Issued s t := by
  have code := (ServicePlatformDoneDecode.sites h.text).2.2.2.2.2.2.2.2.1
  have path := Path.one (site lsr pc (by decide) code)
  have sp : s.x.r RSP - 8 = BootWrapped.stack true := by rw [h.ready.sp,Nat.add_sub_cancel]
  obtain ⟨stack,regs,df,mem,stable⟩ := BootCallSite.call_step s.x 0x101064 (sp.symm ▸ h.ready.hit)
  let t : S := ⟨BootCallSite.call s.x 0x101064,0x101031,s.reads,s.log⟩
  have eq : act s 5 (.call (-51)) = t := by simp only [act,pc]; rfl
  rw [eq] at path
  rw [sp] at stack mem
  have ra : t.x.m.mem (t.x.r RSP) = 0x101064 := by
    change (BootCallSite.call s.x 0x101064).m.mem ((BootCallSite.call s.x 0x101064).r RSP) = _
    rw [stack,mem]; simp [X86.upd]
  refine ⟨t,path,rfl,ra,stack,df.trans h.ready.df,stable.hit h.ready.hit,
    regs 6 (by decide),regs 3 (by decide),congrArg (· % 256) (regs 0 (by decide)),rfl,rfl,?_⟩
  intro a ne
  exact (congrFun mem a).trans (ite_eq_right ne)

private theorem again (lsr : Nat → Nat) (h : Live s) (pc : s.pc = 0x101064) :
    Path lsr s {s with pc := 0x10105a} 1 := by
  have code := (ServicePlatformDoneDecode.sites h.text).2.2.2.2.2.2.2.2.2.1
  have path := Path.one (site lsr pc (by decide) code)
  rw [show act s 2 (.go (-12)) = {s with pc := 0x10105a} by simp only [act,pc]; rfl] at path
  exact path

theorem send_ordered (w : Within B lsr) (h : Live s) (pc : s.pc = 0x10105f) :
    ∃ t n, Path lsr s t n ∧ t.pc = 0x10105a ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 3 = s.x.r 3 ∧ Live t ∧ Off s t ∧ ServiceFinish.poll lsr s.reads B = some t.reads ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (al s.x)] ∧ n + 3*s.reads = 8 + 3*t.reads ∧
      (Ordered lsr s.reads s.log → Ordered lsr t.reads t.log) := by
  obtain ⟨t,enter,c⟩ := issue lsr h pc
  have text : Linked (byte t.x) := ServicePlatformDoneImage.call h.text c.frame
  have ut : Uart t := uart_keep h.uart c.log
  obtain ⟨u,n,r,ret,frame,si,uart,poll,log,cost,order⟩ := ServicePlatformDonePutc.putc_ordered w c.pc ut
  have path := ServicePlatformDoneLift.lift text c.pc c.ra r
  have off : Off s u := fun a ha => (congrFun frame.mem a).trans (c.frame a ha)
  have cont : Live u := h.transfer ⟨by rw [frame.sp,c.sp],frame.df.trans c.df,frame.stable.hit c.hit⟩ off uart
  have back := again lsr cont (ret.trans c.ra)
  rw [c.reads] at poll cost order
  rw [c.log] at order
  rw [c.log,c.value] at log
  refine ⟨_,_,(enter.append path).append back,rfl,si.trans c.si,frame.job.trans c.bx,
    ⟨cont.ready,cont.text,cont.uart⟩,off,poll,log,?_,order⟩
  change 1 + n + 1 + 3*s.reads = 8 + 3*u.reads
  omega

theorem send (w : Within B lsr) (h : Live s) (pc : s.pc = 0x10105f) :
    ∃ t n, Path lsr s t n ∧ t.pc = 0x10105a ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 3 = s.x.r 3 ∧ Live t ∧ Off s t ∧ ServiceFinish.poll lsr s.reads B = some t.reads ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (al s.x)] ∧ n + 3*s.reads = 8 + 3*t.reads := by
  obtain ⟨t,n,a,b,c,d,e,f,g,j,k,_⟩ := send_ordered w h pc
  exact ⟨t,n,a,b,c,d,e,f,g,j,k⟩

#print axioms send_ordered
#print axioms send
end FormLang.Architecture.ServicePlatformDoneCall
