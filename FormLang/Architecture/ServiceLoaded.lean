import FormLang.Architecture.ServiceYieldRAM
import FormLang.Architecture.ServicePeerRestore
import FormLang.Architecture.ServiceAccounts
import FormLang.Architecture.ServiceGuards
import FormLang.Architecture.ServiceFinish

/-! Loaded SERVICE path with two voluntary yields and no asynchronous events.
The supervisor and guest register/cache views use the existing projections.
RAM is threaded through the dispatches, not replaced with the ELF at resume.
The quota ledger is separate and DONE uses console semantics. -/
namespace FormLang.Architecture.ServiceLoaded
open Backend.X64 Guest BootCallSite BootPair BootSerialReturn ServiceRun ServiceCertificate
open Sys.X86Trap (St cpl)

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

def Entries (p : Pair b B lsr) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) :=
  ∃ u x y z v x' y' z' w r,
    ServiceResume.Roundtrip b scratch gf retire u x y z v x' y' z' w ∧
    p.a.guest.x = Shim.resume (firstUser b (reload service z').m.mem) w ∧
    p.a.guest.x.m.mem = (reload service z').m.mem ∧
    BootRestore.execute b (BootRestore.view p.a.out true scratch) = some r ∧
    r.rip = 0x200002 ∧ cpl r = 3 ∧
    p.d.guest.x = Shim.resume (BootSecondEntry.user b p.a.out.m.mem) r

def Guarded {i} (l : Lane b i B lsr) :=
  ServiceGuards.enter b l.irq = some (start l.irq (l.irq.m.mem (token i + 24)))

structure Result (p : Pair b B lsr) (wire : Receipt.Bytes) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) : Prop where
  entries : Entries p scratch gf retire
  flags : p.a.guest.gf = gf ∧ p.d.guest.gf = gf
  guarded : Guarded p.a ∧ Guarded p.d
  accounts : ∀ mem, ServiceAccounts.Checked p mem
  post : Outcome p wire
  observed : ∃ j, ServiceFinish.observe p = some (wire,33,j) ∧ j ≤ 2*rowBound B + 15*B
  decoded : Receipt.readPair wire = some (answer b .a,some 255)
  cost : p.counted + 44 ≤ 95*((job b .a).code.length + (job b .b).code.length) + 22829 + 2*rowBound B

private theorem reads {s t n c} (h : BootSerialReturn.Run lsr c s t n) : t.reads ≤ s.reads+n := by
  induction h with
  | refl => simp
  | @step s t op len n _ _ ih =>
    have le : (BootSerialReturn.exec lsr op len s).reads ≤ s.reads+1 := by
      cases op <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    omega

private theorem limit {i} (l : Lane b i B lsr) : l.t.reads ≤ rowBound B := by
  have h : l.t.reads ≤ 0+l.m := reads l.serial
  rw [Nat.zero_add] at h
  exact Nat.le_trans h l.bound

theorem execute (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (frames : ∀ i, ServiceStart.frameCheck b i) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (w : Within B lsr) :
    ∃ p : Pair b B lsr, Result p uart scratch gf retire := by
  obtain ⟨u,x,y,z,v,x',y',z',r,h⟩ := ServiceResume.roundtrip ok frames scratch gf retire
  obtain ⟨ready,hold⟩ := ServiceYieldRAM.preserved h
  obtain ⟨p,init,a,d,cost⟩ := inheritRAM ready ok exit gf w
  have saved : BootRestore.Retained true (BootInterrupt.save x') p.a.guest.x := by
    rw [init]; exact hold
  obtain ⟨s,run,ip,user,same,_⟩ := ServicePeerRestore.resume ok p.a h.initB h.invokeB h.entryB
    saved (successor ok p.a p.initial).2.2 scratch
  have post := outcome ok exit p
  obtain ⟨j,out,le,decoded,_⟩ := ServiceFinish.result ok exit w p
  refine ⟨p,⟨u,x,y,z,v,x',y',z',r,s,h,init.trans (ServicePeerRestore.inherit_ram h.same _).symm,?_,run,ip,user,
    p.inherited.trans same.symm⟩,⟨a,d⟩,⟨ServiceGuards.linked ok p.a,ServiceGuards.linked ok p.d⟩,
    ServiceAccounts.checked ok p,post,⟨j,out,?_⟩,decoded,?_⟩
  · rw [init]; rfl
  · have ha := limit p.a
    have hd := limit p.d
    omega
  · rw [Pair.counted,post.dispatchA,post.dispatchB]
    have ha := p.a.bound
    have hd := p.d.bound
    omega

end FormLang.Architecture.ServiceLoaded
