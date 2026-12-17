import FormLang.Architecture.ServiceResidentPermitLive
import FormLang.Architecture.ServiceResidentPermitInput
import FormLang.Architecture.ServiceResidentRenewObserved

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

/-- The enabled set used for both tests is inherited, not part of the
hypotheses on a replacement tape. -/
theorem admitted (permit : Has enabled x e)
    (cycle : Renew.Cycle r u w irq k (Notify.post (.active q))) :
    Accepted r enabled u w irq k q := by
  obtain ⟨m,s,lo,prior,rd,sel,nz,time⟩ := arrival cycle
  have mask := (live prior).trans permit
  have eq := Sample.offset rd w
  exact ⟨permit,cycle,⟨m,s,lo,prior,rd,mask,eq,sel,time⟩,
    by rw [← eq]; exact nz, by rw [← eq,← mask]; exact sel.branch.subset⟩

/-- An actual search boundary, including the identity of its CPU and its
clock, is equivalent to admission. Does not require a terminal tape. -/
theorem observe (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Has enabled x e) (ie : Bool) :
    Accepted r enabled u w irq k q ↔
      Renew.drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some (Notify.post (.active q)) ∧
      q.pc = 0x11e4c0 :=
  ⟨fun h => h.cycle.execute ie, fun h => admitted permit ((Renew.observed r lit ie).mpr h)⟩

theorem accept (permit : Has enabled x e) (lit : Renew.Literal x.m.mem)
    (prior : Notify.Cycle r u w m (.send s)) (sample : Sample u w irq s lo hi)
    (nz : requested a w ≠ 0) (ok : requested a w &&& enabled = requested a w) :
    ∃ q, Accepted r enabled u w irq (m+Mask.acceptedCost (lo-s.reads) (hi-lo)) q ∧
      q.reads = hi := by
  have rd := Renew.reader r lit prior
  have eq := Sample.offset rd w
  rw [← eq] at nz ok
  obtain ⟨q,p,reads⟩ := sample.allow rd.ready ((live prior).trans permit) ok
  have pc : q.pc = 0x11e4c0 := by rw [p.branch.pc,Mask.acceptPC,ite_eq_right nz]
  have cycle := Renew.Cycle.later prior rd (Renew.Decision.search p nz pc)
  simp only [Done.extra,Done.finalState,pc,show (0x11e4c0:Nat) ≠ 0x1003da by decide,
    ↓reduceIte,Nat.add_zero,reads] at cycle
  exact ⟨q,admitted permit cycle,reads⟩

#print axioms admitted
#print axioms observe
#print axioms accept

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
