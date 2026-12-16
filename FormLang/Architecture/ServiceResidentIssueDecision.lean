import FormLang.Architecture.ServiceResidentIssueFunded
import FormLang.Architecture.ServiceResidentIssueCompare

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)

private theorem denied {x : XSt} {s : S} {i k} (c : Code x.m.mem)
    (p : Trail i k s ⟨0x11e805,x⟩) (m : x.m.mem = s.cpu.m.mem) (a : Account) :
    ∃ y, Outcome s i a (k+2) .reject y := by
  obtain ⟨y,h,mem,r6,r8⟩ := fail (text c) i
  exact ⟨y,p.join h,mem.trans m,⟨r6,r8⟩,fun _ eq => nomatch eq⟩

/-- Decide from live words. The terminal ticket returns without a row
comparison, and a stale ticket returns before any bank store. -/
theorem decision {x : XSt} {i} {a : Account} {q : Request}
    (c : Code x.m.mem) (hi : i < 16) (ax : x.r 0 = q.epoch) (dx : x.r 2 = i)
    (si : x.r 6 = 1) (mode : x.r 8 = (if q.cancel then 1 else 0)) (len : x.r 11 = q.code.length)
    (bank : account bankLayout x i = a) (fit : Sys.KResident.fits a) :
    ∃ y, Outcome ⟨0x11e682,x⟩ i a (cost a q) (Admission.decideRow bankLayout a (some q)) y := by
  obtain ⟨u,p,m,r⟩ := sentinel (text c) i
  have cu : Code u.m.mem := m.symm ▸ c
  rw [ax] at p
  rw [cost,Admission.decideRow, show bankLayout.terminal = 2^64-1 by rfl]
  by_cases stop : q.epoch = 2^64-1
  · rw [ite_eq_left stop] at p
    rw [ite_eq_left stop,ite_eq_left (Or.inl stop)]
    exact denied cu p m a
  rw [ite_eq_right stop] at p ⊢
  have bu := (account_eq m i).trans bank
  obtain ⟨v,t,mv,index,reg⟩ := compare (text cu) hi (by rw [r]; exact dx) (by rw [bu]; exact fit.1)
  rw [r,ax,bu] at t
  have cv : Code v.m.mem := mv.symm ▸ cu
  by_cases live : q.epoch = a.epoch
  · rw [ite_eq_left live] at t
    have good : ¬q.epoch ≠ a.epoch := fun f => f live
    have both : ¬ (q.epoch = 2^64-1 ∨ q.epoch ≠ a.epoch) := fun e => e.elim stop good
    rw [ite_eq_right good,ite_eq_right both]
    have keep (j) (ne : j ≠ 2) : v.r j = x.r j := by rw [reg j ne,r]
    have room : a.epoch < 2^64-1 := by have := fit.1; omega
    obtain ⟨y,b⟩ := funded (q := q) cv hi ((keep 0 (by decide)).trans (ax.trans live)) index
      ((keep 6 (by decide)).trans si) ((keep 8 (by decide)).trans mode)
      ((keep 11 (by decide)).trans len) ((account_eq mv i).trans bu) fit.2 room
    have path := b.extend (p.join t) (mv.trans m) (keep 1 (by decide)) (keep 9 (by decide))
      (by split; decide; split <;> decide)
    refine ⟨y,?_⟩
    by_cases f : q.cancel = true
    · rw [ite_eq_left f,ite_eq_left f] at path ⊢; exact path
    rw [ite_eq_right f,ite_eq_right f] at path ⊢
    by_cases l : a.fuel < q.code.length
    · rw [ite_eq_left l,ite_eq_left l] at path ⊢; exact path
    · rw [ite_eq_right l,ite_eq_right l] at path ⊢; exact path
  · rw [ite_eq_right live] at t
    rw [ite_eq_left live,ite_eq_left (Or.inr live)]
    exact denied cv (p.join t) (mv.trans m) a

#print axioms decision

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
