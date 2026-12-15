import FormLang.Architecture.ServicePlatformOnline

namespace FormLang.Architecture.ServicePlatformPortAccounts
open ServicePlatformOnline (meter sound)
open Sys.KBootQuota (saved addr)
open ServicePlatformInitBytes (byte)

def account (u : BootSerialReturn.S) := ServicePlatformIntQuota.view (byte u.x)

theorem same {w z fuel cap u rs left v qs rest}
    (a : meter w fuel = some ((u,rs),left)) (b : meter z cap = some ((v,qs),rest)) (i : Bool) :
    account u (saved i) = account v (saved i) ∧
    (∀ d, d < 7 → account u (addr i + d) = account v (addr i + d)) ∧
    BootQuotaChain.NoReplay (account u) i ∧ BootQuotaChain.NoReplay (account v) i := by
  obtain ⟨_,_,_,_,_,s⟩ := (sound a).1.complete.stages
  obtain ⟨_,_,_,_,_,t⟩ := (sound b).1.complete.stages
  obtain ⟨⟨x,_,r⟩,nr⟩ := s.safe.closed i
  obtain ⟨⟨y,_,q⟩,nq⟩ := t.safe.closed i
  refine ⟨x.trans y.symm, ?_, nr, nq⟩
  intro d h
  match d with
  | 0 => exact r.capacity.trans q.capacity.symm
  | 1 => exact r.phase.trans q.phase.symm
  | 2 => exact r.epoch.trans q.epoch.symm
  | 3 => exact r.charge.trans q.charge.symm
  | 4 => exact r.spare.1.trans q.spare.1.symm
  | 5 => exact r.spare.2.1.trans q.spare.2.1.symm
  | 6 => exact r.spare.2.2.trans q.spare.2.2.symm
  | _ + 7 => omega

theorem wiped {w z fuel cap u rs left v qs rest}
    (a : meter w fuel = some ((u,rs),left)) (b : meter z cap = some ((v,qs),rest)) :
    ∀ i p, Sys.KBootPages.privateByte i p → byte u.x p = 0 ∧ byte v.x p = 0 := by
  obtain ⟨_,_,_,_,_,s⟩ := (sound a).1.complete.stages
  obtain ⟨_,_,_,_,_,t⟩ := (sound b).1.complete.stages
  exact fun i p h => ⟨s.safe.retained.wiped i p h, t.safe.retained.wiped i p h⟩

#print axioms same
#print axioms wiped
end FormLang.Architecture.ServicePlatformPortAccounts
