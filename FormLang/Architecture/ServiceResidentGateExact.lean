import FormLang.Architecture.ServiceResidentGateStart
import FormLang.Architecture.ServiceResidentGateIndex
import FormLang.Architecture.ServiceResidentGateWrite
import FormLang.Architecture.ServiceResidentGateKeep
import FormLang.Architecture.ServiceResidentGateCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
/-- The first failing check fixes the return PC, cost and live CPU. Only the
fallthrough after the fifth check may execute the ready-flag store. -/
def outcome (x : XSt) : Nat × S :=
  if x.r 0 = 1 then
    if InTable x then
      if Aligned x then
        if Selected x then
          if x.m.mem (flag x) = 1 then (17, ⟨0x11e5ad, Scheduler.takeFlag x⟩)
          else (16, ⟨0x11e77c, compared x⟩)
        else (13, ⟨0x11e77c, chosen x⟩)
      else (9, ⟨0x11e77c, checked x⟩)
    else (6, ⟨0x11e77c, ranged x⟩)
  else (2, ⟨0x11e77c, tested x⟩)

variable {x : XSt}

private theorem yes {p : Prop} [Decidable p] {n s pc x}
    (a : Trail n s (branch p pc x)) (h : p) : Trail n s ⟨pc,x⟩ := by
  rw [branch,ite_eq_left h] at a
  exact a

private theorem no {p : Prop} [Decidable p] {n s pc x}
    (a : Trail n s (branch p pc x)) (h : ¬p) : Trail n s ⟨0x11e77c,x⟩ := by
  rw [branch,ite_eq_right h] at a
  exact a

theorem before (t : Text x.m.mem) (a : Mapped x) (g : Scheduler.Guard x) :
    Trail 16 (entry x) ⟨0x11e5a1,compared x⟩ := by
  have h := Guard.fits g
  have i : InTable x := ⟨g.base,g.bound⟩
  have p := yes (found t h) g.found
  have q := yes (p.join (range t h a)) i
  have r := yes (q.join (align t)) g.align
  have s := yes (r.join (bit t i)) g.bit
  exact yes (s.join (ready t h a i g.align)) g.set

theorem passed (t : Text x.m.mem) (a : Mapped x) (g : Scheduler.Guard x) :
    Trail 17 (entry x) ⟨0x11e5ad,Scheduler.takeFlag x⟩ :=
  (before t a g).join (clear t a ⟨g.base,g.bound⟩ g.align)

theorem walk (t : Text x.m.mem) (h : Fits x) (a : Mapped x) :
    Trail (outcome x).1 (entry x) (outcome x).2 := by
  unfold outcome
  have p := found t h
  by_cases f : x.r 0 = 1
  case neg => rw [ite_eq_right f]; exact no p f
  rw [ite_eq_left f]
  have q := (yes p f).join (range t h a)
  by_cases i : InTable x
  case neg => rw [ite_eq_right i]; exact no q i
  rw [ite_eq_left i]
  have r := (yes q i).join (align t)
  by_cases al : Aligned x
  case neg => rw [ite_eq_right al]; exact no r al
  rw [ite_eq_left al]
  have s := (yes r al).join (bit t i)
  by_cases b : Selected x
  case neg => rw [ite_eq_right b]; exact no s b
  rw [ite_eq_left b]
  have u := (yes s b).join (ready t h a i al)
  by_cases v : x.m.mem (flag x) = 1
  case neg => rw [ite_eq_right v]; exact no u v
  rw [ite_eq_left v]
  exact (yes u v).join (clear t a i al)

theorem good (g : Scheduler.Guard x) : outcome x = (17, ⟨0x11e5ad,Scheduler.takeFlag x⟩) := by
  have i : InTable x := ⟨g.base,g.bound⟩
  rw [outcome,ite_eq_left g.found,ite_eq_left i,ite_eq_left (show Aligned x from g.align),
    ite_eq_left (show Selected x from g.bit),ite_eq_left (show x.m.mem (flag x) = 1 from g.set)]

#print axioms before
#print axioms passed
#print axioms walk
#print axioms good

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
