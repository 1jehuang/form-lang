import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe

/-- A single clean miss can park the projected reader without a wake. -/
theorem absent {x} {s : S} (a : Mask.Start x s) (d : Status) :
    ∃ st irq k t, Window st 1 ∧ Mask.Stuck st d irq s k t ∧
      Mask.follow st d irq (k+1) s = none := by
  let st : Status := fun i => if i = s.reads then 0 else 1
  have q : Traffic.Quiet st false s.reads 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [st]
  have no : ¬ Mask.Enough (fun _ => none) s.reads 1 := by
    intro h
    obtain ⟨_, impossible, _⟩ := h 0 (by decide)
    contradiction
  obtain ⟨k,t,h⟩ := a.starved q no d
  refine ⟨st,_,k,t,?_,h,?_⟩
  · intro i quiet
    by_cases e : i = s.reads
    · have bad := (quiet 1 (by decide)).2
      simp [st,e] at bad
    · have bad := (quiet 0 (by decide)).2
      simp [st,e] at bad
  · apply Classical.byContradiction
    intro ne
    exact Nat.not_succ_le_self k ((h.cost _).mp ne)

/-- Even uninterrupted vector 32 offers cannot force a nonquiet sample. -/
theorem silent {x} {s : S} (a : Mask.Start x s) (d : Status) :
    ∃ st irq, (∀ i, Mask.Offered irq i) ∧ Mask.Forever st d irq s ∧
      ∀ cap, ¬ Window st cap := by
  let irq : Mask.Supply := fun _ => some ⟨true, fun v => v == 32⟩
  have offers : ∀ i, Mask.Offered irq i := fun _ => ⟨_,rfl,rfl,rfl⟩
  have q : ∀ n, Traffic.Quiet (fun _ => 0) false s.reads n :=
    fun _ _ _ => by simp
  exact ⟨_,irq,offers,a.forever q (fun _ _ _ => offers _) d,
    fun cap w => w s.reads (q (cap+1))⟩

#print axioms absent
#print axioms silent

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
