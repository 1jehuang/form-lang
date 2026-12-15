import FormLang.Architecture.ServicePlatformShimStep
import FormLang.Architecture.ServicePlatformInvoke

namespace FormLang.Architecture.ServicePlatformNormalizeGuest
open Backend.X64 BootByteWalk

/-- The same register and memory states connect the shim, guest, RET and
ordered stores. The last fetch decodes INT 129 but does not deliver it. -/
def Post (t : Sys.KBootPages.Tenant) (out : ServicePlatformFirstResume.Output)
    (op : Guest.Shim.Op) (len : Nat) (post : Bytes) (fuel : Nat) (ax : XSt)
    (ip : Nat) (w : Bytes) : Prop :=
  ∃ p x m q z b k y c u v d s a e r h n,
    ServicePlatformShimStep.beginJob t out op len post = some (p,x,m) ∧
    ServicePlatformShimStep.run 11 p x m = some (q,z,b) ∧
    q = 0x200050 ∧
    ServicePlatformInvokeStep.run fuel q z b = some (k,y,c) ∧
    ServicePlatformInvokeStep.leave k y c = some (u,v,d) ∧
    ServicePlatformInvokeExit.store u v d = some (s,a,e) ∧
    ServicePlatformInvokeExit.store s a e = some (r,ax,h) ∧
    ServicePlatformInvokeExitFetch.fetch r ax h = some (.interrupt 129,n,w) ∧
    ip = r+n

theorem post {t out op len post fuel ax ip w z b}
    (shim : ServicePlatformShimStep.finishJob t out op len post = some (z,b))
    (pub : ServicePlatformInvoke.finish fuel z b = some (ip,ax,w)) :
    Post t out op len post fuel ax ip w := by
  unfold ServicePlatformShimStep.finishJob at shim
  obtain ⟨⟨p,x,m⟩, start, shim⟩ := Option.bind_eq_some_iff.mp shim
  obtain ⟨⟨q,z',b'⟩, call, shim⟩ := Option.bind_eq_some_iff.mp shim
  obtain ⟨_, entry, result⟩ := Option.bind_eq_some_iff.mp shim
  cases Option.some.inj result
  have eq : q = 0x200050 := by
    unfold guard at entry
    split at entry <;> first | assumption | contradiction
  subst q
  unfold ServicePlatformInvoke.finish at pub
  obtain ⟨⟨u,v,d⟩, body, exit⟩ := Option.bind_eq_some_iff.mp pub
  unfold ServicePlatformInvokeFuel.attempt at body
  obtain ⟨⟨k,y,c⟩, run, ret⟩ := Option.bind_eq_some_iff.mp body
  unfold ServicePlatformInvokeExit.finish at exit
  obtain ⟨⟨s,a,e⟩, first, exit⟩ := Option.bind_eq_some_iff.mp exit
  obtain ⟨⟨r,j,h⟩, second, exit⟩ := Option.bind_eq_some_iff.mp exit
  obtain ⟨⟨i,n,l⟩, fetch, result⟩ := Option.bind_eq_some_iff.mp exit
  split at result <;> try contradiction
  rename_i heq
  cases heq
  cases Option.some.inj result
  exact ⟨p,x,m,_,_,_,k,y,c,u,v,d,s,a,e,r,h,n,start,call,rfl,run,ret,first,second,fetch,rfl⟩

#print axioms post
end FormLang.Architecture.ServicePlatformNormalizeGuest
