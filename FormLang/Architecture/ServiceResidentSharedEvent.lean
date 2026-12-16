import FormLang.Architecture.ServiceResidentSharedDevice
import FormLang.Architecture.ServiceResidentSharedSlots
import FormLang.Architecture.ServiceResidentBusTables

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

variable {m : Bytes}

private theorem local_blend (c : Bytes) : LocalEdit (blend c) := by
  constructor
  · intro a b p eq
    simp only [blend,eq]
  · intro n t p hp
    exact ite_eq_right (show ¬Safe p from fun ok => ok.2 t hp)

/-- Compare whole interspersed walks and checked requests on a changed
controller image, preserving *all* accessed bytes and ordered replies. -/
theorem commute {b : ByteArray} (c : Bytes) (h : ServiceResidentPages.Ready b m)
    (q : List ServiceResidentDma.Event) :
    ServiceResidentDma.run b q (blend c m) =
      (blend c (ServiceResidentDma.run b q m).1, (ServiceResidentDma.run b q m).2) := by
  induction q generalizing m with
  | nil => rfl
  | cons e q ih =>
    cases e with
    | page t v =>
      simp only [ServiceResidentDma.run, (local_blend c).walk h t v, ih (h.after (t,v))]
    | dma r =>
      have ready : ServiceResidentPages.Ready b (Hardware.ServiceDma.step r m).1 :=
        (ServiceResidentDma.history h [.dma r]).1
      simp only [ServiceResidentDma.run, device, ih ready]

private theorem fill_blend (c n : Bytes) (p : Prime.Mem) : fill (blend c n) p = fill n p := by
  funext a
  unfold fill
  split
  · rfl
  · next ha =>
    apply ServiceResidentDma.read_eq
    intro b lo hi
    have align : a%8 = 0 := by omega
    have miss : ¬ Safe b := by
      intro hit
      have ok := (aligned b).mpr hit
      rw [show b-b%8 = a by omega] at ok
      exact ha (.inl ok)
    exact ite_eq_right miss

theorem absorb (c n : Bytes) (v : State) : install (blend c n) v = install n v := by
  cases v with
  | prior h => cases h <;> simp only [install, prior, setup, fill_blend]
  | intake p s | refusal p s _ => simp only [install, setup, input, backing, fill_blend]

#print axioms commute
#print axioms absorb
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
