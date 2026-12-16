import FormLang.Architecture.ServiceResidentIssuePaid
import FormLang.Architecture.ServiceResidentIssueFuel
import FormLang.Architecture.ServiceResidentIssueCancel
import FormLang.Architecture.ServiceResidentIssueCheck
import FormLang.Architecture.ServiceResidentIssueOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)
open Admission (Decision)

private theorem purchase {x : XSt} {i} {a : Account} {q : Request}
    (c : Code x.m.mem) (hi : i < 16) (ax : x.r 0 = a.epoch) (dx : x.r 2 = 16*i)
    (mode : x.r 8 = 0) (len : x.r 11 = q.code.length) (bank : account bankLayout x i = a)
    (fit : a.fuel < 2^64) (room : a.epoch < 2^64-1) :
    ∃ y, Outcome ⟨0x11e6a6,x⟩ i a (if a.fuel < q.code.length then 5 else 7)
      (if a.fuel < q.code.length then .reject else .run q) y := by
  obtain ⟨u,p,mu,fuel,r⟩ := balance (text c) hi dx (by rw [bank]; exact fit)
  rw [bank,len] at p
  rw [bank] at fuel
  have cu : Code u.m.mem := mu.symm ▸ c
  have zero := (r 8 (by decide)).trans mode
  by_cases lack : a.fuel < q.code.length
  · rw [ite_eq_left lack] at p
    rw [ite_eq_left lack,ite_eq_left lack]
    obtain ⟨v,s,mv,si,r8⟩ := low (text cu) i
    exact ⟨v,p.join s,mv.trans mu,⟨si,r8.trans zero⟩,fun _ h => nomatch h⟩
  rw [ite_eq_right lack] at p
  rw [ite_eq_right lack,ite_eq_right lack]
  have n := (r 11 (by decide)).trans len
  have ep := (r 0 (by decide)).trans ax
  obtain ⟨v,w,s,t,mv,mw,wx,ws,w8,w1,w9⟩ := pay cu hi ((r 2 (by decide)).trans dx)
    (by rw [ep]; exact room) (by rw [fuel]; exact fit) (by rw [fuel,n]; omega)
  rw [mu,ep] at mv
  rw [mv,fuel,n] at mw
  rw [ep] at wx
  rw [fuel,n] at ws
  refine ⟨w,(p.join s).join t,mw,⟨wx,ws,w8.trans zero⟩,?_⟩
  exact fun _ _ => ⟨w1.trans (r 1 (by decide)),w9.trans (r 9 (by decide)),v,p.join s,mv,t⟩

/-- A matching nonterminal epoch can cancel before reading the balance.
An exact balance permits the purchase and leaves zero fuel. -/
theorem funded {x : XSt} {i} {a : Account} {q : Request}
    (c : Code x.m.mem) (hi : i < 16) (ax : x.r 0 = a.epoch) (dx : x.r 2 = 16*i)
    (si : x.r 6 = 1) (mode : x.r 8 = (if q.cancel then 1 else 0)) (len : x.r 11 = q.code.length)
    (bank : account bankLayout x i = a) (fit : a.fuel < 2^64) (room : a.epoch < 2^64-1) :
    ∃ y, Outcome ⟨0x11e69d,x⟩ i a (if q.cancel then 6 else if a.fuel < q.code.length then 7 else 9)
      (if q.cancel then .cancel else if a.fuel < q.code.length then .reject else .run q) y := by
  obtain ⟨u,p,m,r⟩ := command (text c) i (by rw [mode]; split <;> decide)
  have cu : Code u.m.mem := m.symm ▸ c
  rw [mode] at p
  by_cases flag : q.cancel = true
  · simp only [flag,ite_true, Nat.one_ne_zero,ite_false] at p ⊢
    obtain ⟨v,s,mv,s6,s8⟩ := cancel cu hi (by rw [r]; exact dx) (by rw [r,ax]; exact room)
    rw [m,r,ax] at mv
    rw [r,si] at s6
    exact ⟨v,p.join s,mv,⟨s6,s8⟩,fun _ h => nomatch h⟩
  simp only [flag] at p mode ⊢
  obtain ⟨v,t⟩ := purchase (q := q) cu hi (by rw [r]; exact ax) (by rw [r]; exact dx)
    (by rw [r]; exact mode) (by rw [r]; exact len) ((account_eq m i).trans bank) fit room
  have vpath := t.extend p m (by change u.r 1 = x.r 1; rw [r]) (by change u.r 9 = x.r 9; rw [r])
    (by split <;> decide)
  refine ⟨v,?_⟩
  by_cases h : a.fuel < q.code.length <;> simp only [h] at vpath ⊢ <;> exact vpath

#print axioms funded

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
