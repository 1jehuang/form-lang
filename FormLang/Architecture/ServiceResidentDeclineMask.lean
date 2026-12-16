import FormLang.Architecture.ServiceResidentSubmitOpening

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Selection rules out every other fate of the fixed resident mask clock. -/
theorem operands {x s st d f n v} (a : Mask.Start x s) (p : Mask.Clock st d f s n v)
    (sel : Mask.Selected d s v) : v.bx = 0x3fd ∧ v.r12 = 0x3f8 := by
  rcases a.total st d f with forever | ⟨_, _, stuck⟩ | ⟨_, u, c, ret, _⟩ | ⟨_, _, _, seen, en, _⟩
  · obtain ⟨u, path, _⟩ := forever.every (n+1)
    exact False.elim (Nat.not_succ_le_self n ((p.cost (n+1)).mp (by rw [path.run]; simp)))
  · obtain ⟨u, path, _, live⟩ := stuck.cuts n ((stuck.cost n).mp ((p.cost n).mpr (Nat.le_refl n)))
    have eq := Option.some.inj (path.run.symm.trans p.path.run)
    subst u
    exact False.elim (live p.done)
  · have eq := (Mask.unique c p).2
    subst u
    have pc := ret.pc.symm.trans sel.pc
    unfold Mask.acceptPC at pc
    split at pc <;> contradiction
  · obtain ⟨_, _, _, _, clock, _, _, regs⟩ := a.accept_ports seen en
    rw [(Mask.unique p clock).2]
    exact regs

theorem keep_mask {st d n s t} (text : Mask.Text s.base.m.mem) (p : Trail st d n s t) :
    Mask.Text t.base.m.mem := by
  have block (a n : Nat) (lo : 0x11e428 ≤ a) (hi : a+n ≤ 0x11e4c0) :
      ServiceLoader.block (Prime.image t.base.m.mem) a n =
        ServiceLoader.block (Prime.image s.base.m.mem) a n := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [p.keep _ (by unfold Away; omega)]
  exact ⟨(block _ _ (by decide) (by decide)).trans text.poll,
    (block _ _ (by decide) (by decide)).trans text.exit,
    (block _ _ (by decide) (by decide)).trans text.read,
    (block _ _ (by decide) (by decide)).trans text.guard⟩

#print axioms operands
#print axioms keep_mask

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
