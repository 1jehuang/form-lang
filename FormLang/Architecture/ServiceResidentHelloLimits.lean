import FormLang.Architecture.ServiceResidentHelloWalk
import FormLang.Architecture.ServiceResidentHelloCuts
import FormLang.Architecture.ServiceResidentHelloMin
import FormLang.Architecture.ServiceResidentHelloSharp

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

theorem maxima {x u} (p : Prime.Setup x u) :
    (∃ st s, run u.mem st 56000042 (start u) = some s ∧ s.pc = 0x11e21d ∧ s.reads = 7000000) ∧
    (∃ st s, run u.mem st 56000040 (start u) = some s ∧ s.pc = 0x1003da ∧ s.reads = 7000000) := by
  constructor
  · obtain ⟨st, w, cost⟩ := sharp.1
    obtain ⟨s, h, _, e⟩ := execute p w
    rw [cost] at h
    exact ⟨st, s, h, (e.accepted rfl).1, e.count⟩
  · obtain ⟨st, xs, w, cost⟩ := sharp.2
    obtain ⟨s, h, _, e⟩ := execute p w
    rw [cost] at h
    exact ⟨st, s, h, (e.rejected rfl).1, e.count⟩

private theorem recover {x u st n s} (p : Prime.Setup x u)
    (h : run u.mem st n (start u) = some s) (done : stopped s.pc) :
    ∃ j ok xs, Traffic.Walk st 0 (Traffic.send bytes) j ok xs ∧
      bill st j ok xs.length = n ∧ Ends j ok s := by
  obtain ⟨j, ok, xs, w, _⟩ := ServiceResident.Abort.finite st 0 (Traffic.send bytes)
    (by decide +kernel)
  obtain ⟨t, ht, _, e⟩ := execute p w
  have cost := («exact» ht e.stop n).mp ⟨s, h, done⟩
  rw [← cost, h] at ht
  exact ⟨j, ok, xs, w, cost.symm, (Option.some.inj ht).symm ▸ e⟩

theorem quick {x u} (p : Prime.Setup x u) (st : ServicePilotWirePoll.Status) :
    (∃ s, run u.mem st 98 (start u) = some s ∧ s.pc = 0x11e21d) ↔
      ∀ i, i < 7 → Traffic.Ready st true i := by
  rw [← fastest]
  constructor
  · rintro ⟨s, h, pc⟩
    obtain ⟨j, ok, xs, w, cost, e⟩ := recover p h (.inl pc)
    cases ok with
    | false => exact absurd (pc.symm.trans (e.rejected rfl).1) (by decide)
    | true =>
      obtain rfl := ((bound w).1 rfl).1
      exact ⟨j, w, cost⟩
  · rintro ⟨j, w, cost⟩
    obtain ⟨s, h, _, e⟩ := execute p w
    rw [cost] at h
    exact ⟨s, h, (e.accepted rfl).1⟩

theorem immediate_error {x u} (p : Prime.Setup x u) (st : ServicePilotWirePoll.Status) :
    (∃ s, run u.mem st 8 (start u) = some s ∧ s.pc = 0x1003da) ↔ st 0 &&& 0x1e ≠ 0 := by
  rw [← earliest]
  constructor
  · rintro ⟨s, h, pc⟩
    obtain ⟨j, ok, xs, w, cost, e⟩ := recover p h (.inr pc)
    cases ok with
    | true => exact absurd (pc.symm.trans (e.accepted rfl).1) (by decide)
    | false => exact ⟨j, xs, w, cost⟩
  · rintro ⟨j, xs, w, cost⟩
    obtain ⟨s, h, _, e⟩ := execute p w
    rw [cost] at h
    exact ⟨s, h, (e.rejected rfl).1⟩

#print axioms maxima
#print axioms quick
#print axioms immediate_error

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
