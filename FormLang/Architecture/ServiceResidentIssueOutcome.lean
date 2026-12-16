import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)
open Admission (Decision)

/-- Only a paid request retires the second bank store. The interruptible
cut here has the new epoch but the old balance, not the final debit. -/
structure Outcome (s : S) (i : Nat) (a : Account) (n : Nat) (d : Decision) (y : XSt) : Prop where
  path : Trail i n s ⟨target d,y⟩
  mem : y.m.mem = writes s.cpu.m.mem i a d
  reply : Reply y a d
  paid : ∀ q, d = .run q → y.r 1 = s.cpu.r 1 ∧ y.r 9 = s.cpu.r 9 ∧
    ∃ z, Trail i (n-1) s ⟨0x11e6c4,z⟩ ∧
      z.m.mem = X86.upd s.cpu.m.mem (0x11b800+16*i) (a.epoch+1) ∧
      Trail i 1 ⟨0x11e6c4,z⟩ ⟨0x11e6cb,y⟩

theorem Outcome.extend {s t i a k n d y} (h : Outcome t i a n d y)
    (p : Trail i k s t) (m : t.cpu.m.mem = s.cpu.m.mem)
    (cx : t.cpu.r 1 = s.cpu.r 1) (r9 : t.cpu.r 9 = s.cpu.r 9) (hn : 1 ≤ n) :
    Outcome s i a (k+n) d y := by
  refine ⟨p.join h.path, h.mem.trans (by rw [m]), h.reply, ?_⟩
  intro q eq
  obtain ⟨u,v,z,pre,mem,last⟩ := h.paid q eq
  refine ⟨u.trans cx,v.trans r9,z,?_,mem.trans (by rw [m]),last⟩
  rw [show k+n-1 = k+(n-1) by omega]
  exact p.join pre

theorem account_eq {x y : XSt} (m : y.m.mem = x.m.mem) (i : Nat) :
    account bankLayout y i = account bankLayout x i := by rw [account,account,m]

#print axioms Outcome.extend
#print axioms account_eq

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
