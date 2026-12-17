import FormLang.Architecture.ServiceResidentEchoMask

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem returned {s x y m c} (a : Scheduler.Returned s x y m c) : x.r 13 = m := by
  obtain ⟨_, w, run, _, rfl⟩ := a.path
  have push (t : XSt) : (exec1 (.push 0) t).r 13 = t.r 13 := by
    have store (u : XSt) : (x86 (.st RSP 0) u).r = u.r := by
      simp only [x86, X86.step]
      split <;> rfl
    simp only [exec1, store]
    rfl
  have live : (Scheduler.enter s x).r 13 = x.r 13 := by
    apply (push ((Scheduler.arguments s x).set 0 (s.pc + 5))).trans
    cases s <;> rfl
  exact ((run.preserved 13 (by decide)).trans live).symm.trans a.mask

theorem picked {x u m c} (p : Scheduler.Pick x u m c) :
    u.r 13 = x.r 13 ∧ (u.r 13).testBit c.owner = true := by
  obtain ⟨z, a, g, eq, _⟩ := p.call
  refine ⟨p.mask.trans (returned a).symm, ?_⟩
  rw [p.mask, ← a.mask, ← eq]
  exact g.bit

theorem completed {ram f nonce n s t fs u e y w b j}
    (d : Issue.Settled ram f nonce n s t fs u e y w b j) :
    (Controller.complete b e.frame.owner).r 13 = Scheduler.unmark (u.r 13) e.frame.owner := by
  obtain ⟨_, _, delivery⟩ := d.projected
  have regs (i : Nat) : (Controller.publish b e.frame.owner).r i = b.r i :=
    (show ∀ z : XSt, (Publish.advance z).r i = z.r i from fun _ => rfl) _ |>.trans (d.clearSlot.keep.regs i)
  simp only [Controller.complete, Scheduler.advance, XSt.set, regs, d.caller.2.1,
    d.caller.2.2.1, delivery.index]
  rfl

#print axioms returned
#print axioms picked
#print axioms completed
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
