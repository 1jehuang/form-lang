import FormLang.Architecture.ServicePlatformSwitchWindow
import FormLang.Architecture.ServicePlatformPeerResume

namespace FormLang.Architecture.ServicePlatformVoluntaryPeer
open Backend.X64 ServicePlatformPeerResume
open ServicePlatformFirstResume (Output)

structure Same (q out : Output) : Prop where
  root : q.cpu.m.cr3 = out.cpu.m.cr3
  ram : q.ram = out.ram
  user : q.user = out.user
  cf : q.cpu.cf = out.cpu.cf
  zf : q.cpu.zf = out.cpu.zf

open ServicePlatformFirstSwitch BootByteWalk

private theorem beginSame {i m x n} {w v : XSt}
    (root : w.m.cr3 = v.m.cr3) (pick : w.r 0 = v.r 0)
    (ok : beginJobAt i v m = some (x,n)) :
    ∃ y, beginJobAt i w m = some (y,n) ∧ y.m.cr3 = x.m.cr3 ∧ y.r 0 = x.r 0 := by
  have switched (a : Nat) : (switch w a).m.cr3 = (switch v a).m.cr3 := rfl
  simp only [beginJobAt, root, pick, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨u,h,⟨b,p⟩,read,⟨z,d⟩,step,t,g,rfl,rfl⟩ := ok
  have eq := (ServicePlatformSwitchWindow.block read).1
  subst b
  rw [ServicePlatformSwitchStep.publish] at step
  cases step
  refine ⟨_,⟨u,h,(_,p),read,_,ServicePlatformSwitchStep.publish w p,t,?_,rfl,?_⟩,?_⟩
  · rw [pick, switched]
    exact g
  · rw [pick]
  · exact ⟨by rw [pick, switched], pick⟩

private theorem armSame {i m x n} {w v : XSt}
    (root : w.m.cr3 = v.m.cr3) (pick : w.r 0 = v.r 0)
    (ok : armAt i v m = some (x,n)) :
    ∃ y, armAt i w m = some (y,n) ∧ y.m.cr3 = x.m.cr3 ∧ y.cf = x.cf ∧ y.zf = x.zf := by
  have raised (a : Nat) : (stack w a).r RSP = (stack v a).r RSP := by
    change w.r 0 + a = v.r 0 + a
    rw [pick]
  have lowered (a b : Nat) : (lower (stack w a) b).r RSP = (lower (stack v a) b).r RSP :=
    congrArg (· - b) (raised a)
  simp only [armAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨⟨b,p⟩,read,⟨z,d⟩,step,t,g,rfl,rfl⟩ := ok
  have eq := (ServicePlatformSwitchWindow.block read).1
  subst b
  rw [ServicePlatformSwitchStep.arm] at step
  cases step
  refine ⟨_,⟨(_,p),read,_,ServicePlatformSwitchStep.arm w p,t,?_,rfl,?_⟩,root,?_,?_⟩
  · rw [lowered]
    exact g
  · rw [raised]
  all_goals simp only [lower, raised]

private theorem restoreSame {i m scratch q} {w v : XSt}
    (root : w.m.cr3 = v.m.cr3) (cf : w.cf = v.cf) (zf : w.zf = v.zf)
    (ok : restoreAt i v m scratch = some q) :
    ∃ q', restoreAt i w m scratch = some q' ∧ Same q' q := by
  simp only [restoreAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at ok ⊢
  obtain ⟨⟨b,p⟩,read,u,exec,t,g,rfl⟩ := ok
  have eq := (ServicePlatformSwitchWindow.block read).1
  subst b
  rw [ServicePlatformSwitchReturn.restore_eq] at exec
  refine ⟨_,⟨(_,p),read,u,?_,t,g,rfl⟩,?_⟩
  · rw [ServicePlatformSwitchReturn.restore_eq]
    exact exec
  -- Expose the record before projecting flags to avoid reducing the RAM reader.
  simp only [ServicePlatformFirstData.replace]
  exact ⟨root,rfl,rfl,cf,zf⟩

theorem resume {i} {w v : XSt} {scratch q}
    (root : w.m.cr3 = v.m.cr3) (pick : w.r 0 = v.r 0)
    (bytes : ServicePlatformInitBytes.byte w = ServicePlatformInitBytes.byte v)
    (ok : runAt i v scratch = some q) :
    ∃ q', runAt i w scratch = some q' ∧ Same q' q := by
  simp only [runAt, bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨⟨x,n⟩,start,⟨z,p⟩,arm,restore⟩ := ok
  obtain ⟨y,first,r,a⟩ := beginSame root pick start
  obtain ⟨u,second,s,c,f⟩ := armSame r a arm
  obtain ⟨q',last,same⟩ := restoreSame s c f restore
  exact ⟨q',⟨(y,n),first,(u,p),second,last⟩,same⟩

#print axioms resume
end FormLang.Architecture.ServicePlatformVoluntaryPeer
