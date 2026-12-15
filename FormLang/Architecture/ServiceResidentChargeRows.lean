import FormLang.Architecture.ServiceResidentChargeState
import FormLang.Architecture.ServiceResidentChargeFrame
import FormLang.Architecture.ServiceResidentOwner

/-! Owner separation and uniqueness of the resident snapshot projection. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

variable {ram other : BootByteWalk.Bytes} {x y v w : XSt} {h g : Header} {es fs : List Entry}

theorem Snapshot.separate (a : Snapshot ram x h es v) (b : Snapshot other y g fs w)
    (i : Nat) (hi : i < 16) (initial : bank h.accounts i = bank g.accounts i)
    (visible : (owned i es).map Entry.frame = (owned i fs).map Entry.frame) :
    charges i es = charges i fs ∧
    (owned i es).filterMap ServiceResidentCalls.work = (owned i fs).filterMap ServiceResidentCalls.work ∧
    (owned i es).map (fun e => (e.response,e.post)) =
      (owned i fs).map (fun e => (e.response,e.post)) ∧
    Admission.account Admission.bankLayout v i = Admission.account Admission.bankLayout w i := by
  obtain ⟨_, _, ha, va⟩ := a.state
  obtain ⟨_, _, hb, vb⟩ := b.state
  obtain ⟨view, cost, work⟩ := ServiceResident.separate ha hb initial visible
  refine ⟨cost, work, congrArg Prod.fst view, ?_⟩
  rw [va.held i hi, vb.held i hi]
  exact congrArg Prod.snd view

theorem Snapshot.unique (a : Snapshot ram x h es v) (b : Snapshot other y h es w) :
    ServicePilotRecurring.counter v = ServicePilotRecurring.counter w ∧
    v.m.mem 0x11b400 = w.m.mem 0x11b400 ∧
    ∀ i, i < 16 → Admission.account Admission.bankLayout v i = Admission.account Admission.bankLayout w i :=
  ⟨a.numbered.2.2.trans b.numbered.2.2.symm, a.numbered.1.trans b.numbered.1.symm,
    fun i hi => (a.separate b i hi rfl rfl).2.2.2⟩

#print axioms Snapshot.separate
#print axioms Snapshot.unique
end FormLang.Architecture.ServiceResident.Charge
