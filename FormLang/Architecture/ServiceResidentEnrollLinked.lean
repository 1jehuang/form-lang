import FormLang.Architecture.ServiceResidentEnrollEarly
import FormLang.Architecture.ServiceResidentEnrollRejected
import FormLang.Architecture.ServiceResidentEnrollPassed
import FormLang.Architecture.ServiceResidentEnrollLast

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident.Raw

variable {ram x p st d j xs tag i b n ys u r}

/-- The last IN of the nonce precedes the header and consumes exactly
one input byte. The mask is not consumed in the first 15 samples. -/
theorem nonce_cut (a : Nonce.Report x p st d j xs tag i b n true ys u r) (nz : n ≠ 0) :
    15 ≤ b ∧ b ≤ 15000000 ∧ ∀ ie, Nonce.Timeline x ie st d (1512+8*b) (.intake p r) := by
  have size : ys.length = 8 := a.read.size
  have pc := (a.read.next rfl nz).1
  have low := (a.onward rfl nz).2.1
  rw [size,nonce_cost st a.samples.1 nz] at low
  have high := a.greeting.size
  have le := a.samples.2.1
  refine ⟨by omega,by omega,?_⟩
  intro ie
  have trace := a.all ie
  rw [size,nonce_cost st a.samples.1 nz,Nonce.terminal,
    ite_eq_right (show r.pc ≠ 0x1003da by rw [pc]; decide)] at trace
  exact trace

/-- The header pieces are in actual serial order, including zero masks
and interrupts before the next field is completed. -/
theorem join_receipt {cpu plan f limit} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (rct : Receipt ram x f st d limit j xs tag)
    (a : Nonce.Report x p st d j xs tag i b n true ys u r) (nz : n ≠ 0) :
    Linked ram x st d j xs tag := by
  obtain ⟨lo,hi,prior⟩ := nonce_cut a nz
  obtain ⟨h,z,pass,zs,g,rfl,read,w,src,le,⟨rest,eq⟩,refuse⟩ := split rct a nz
  obtain ⟨k,v,result⟩ := execute boot set read g w src
  by_cases bad : pass = false ∨ h.enabled = 0
  · obtain ⟨rfl,rfl,rfl⟩ := refuse bad
    exact .inl (declined g read hi prior w result bad)
  · obtain ⟨ok,enabled⟩ := not_or.mp bad
    have yes : pass = true := by simpa using ok
    subst pass
    obtain ⟨valid,rfl,_⟩ := result.success rfl enabled
    refine .inr ⟨h,v,rest,passed valid read lo hi prior w src result,
      by rw [result.count.1]; exact le,eq,?_⟩
    have full := a.walk
    rw [all_ops a.walk] at full
    rw [result.count.1]
    exact (a.greeting.walk.append full).append w

theorem linked {cpu plan f limit} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (rct : Receipt ram x f st d limit j xs tag) (front : Nonce.Linked x p st d j xs tag) :
    Linked ram x st d j xs tag := by
  rcases front with ⟨u,e,tag,empty,clock⟩ | ⟨i,b,n,ok,ys,u,r,a⟩
  · exact .inl (greeting_fail e tag empty clock)
  by_cases bad : ok = false ∨ n = 0
  · exact .inl (nonce_fail a bad)
  obtain ⟨yes,nz⟩ := not_or.mp bad
  have pass : ok = true := by simpa using yes
  subst ok
  exact join_receipt boot set rct a nz

#print axioms nonce_cut
#print axioms join_receipt
#print axioms linked

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
