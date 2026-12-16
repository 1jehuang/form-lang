import FormLang.Architecture.ServiceResidentEnrollEval

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Footprints of instructions that read or write operands. Bounds are on
actual pre-state pointers, not on a reconstructed header. -/
def Permit (s : S) : Op → Prop
  | .storeDi => 0x11afcc ≤ prev s.di ∧ prev s.di < 0x11afce
  | .store8 => 0x11b800 ≤ prev s.r8 ∧ prev s.r8 < 0x11b900
  | .store11 => 0x11b800 ≤ prev s.r11 ∧ prev s.r11 < 0x11b900
  | .load => (0x1007c8 ≤ prev s.r8 ∧ prev s.r8 < 0x1007cd) ∨
             (0x11b408 ≤ prev s.r8 ∧ prev s.r8 < 0x11b410)
  | .mask | .saveBP | .loadBP | .save13 | .save14 | .save3 | .save12 | .save15 => s.sp = 0x11af90
  | .ret => s.sp = 0x11b018
  | _ => True

structure Access (s : S) : Prop where
  lo : 0x11e265 ≤ s.pc
  hi : s.pc < 0x11e428
  data : ∀ {op w}, fetch s.base.m.mem s.pc = some (op,w) → Permit s op

/-- Evidence about the existing step. This is a logical trace, not a
second interpreter or a guard that can block an unsafe step. -/
def Trail (st d : Status) : Nat → S → S → Prop
  | 0, s, t => s = t
  | n+1, s, t => Access s ∧ ∃ u, step st d s = some u ∧ Trail st d n u t

variable {st d : Status} {n k : Nat} {s t u : S}

theorem Trail.run (h : Trail st d n s t) : Enroll.run st d n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from h)
  | succ n ih =>
    obtain ⟨_,v,hv,r⟩ := h
    rw [Enroll.run,hv]
    exact ih r

theorem Trail.join (a : Trail st d n s t) (b : Trail st d k t u) : Trail st d (n+k) s u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,show s = t from a]; exact b
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := a
    rw [Nat.succ_add]
    exact ⟨ok,v,hv,ih r⟩

theorem logStep {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (bounds : 0x11e265 ≤ pc ∧ pc < 0x11e428) (ok : port s op = true)
    (data : Permit s op) (rest : Trail st d n (act st d op w s) t) : Trail st d (n+1) s t := by
  have go : ¬stopped pc := by unfold stopped; omega
  refine ⟨⟨by rw [here]; exact bounds.1,by rw [here]; exact bounds.2,?_⟩,_,?_,rest⟩
  · intro op' k h
    rw [here,site] at h
    cases h
    exact data
  · unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act st d op w s) else none) = _
    exact ite_eq_left ok

#print axioms Trail.run
#print axioms Trail.join
#print axioms logStep

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
