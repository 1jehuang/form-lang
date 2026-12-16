import FormLang.Architecture.ServiceResidentFrontFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentWipe ServiceResident.Raw
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)

open Hardware.ServiceDma (AgreeOutside)
open ServiceResidentDma (Event reserved requests)
open ServiceResidentPages (Ready)

variable {ram : BootByteWalk.Bytes} {x : XSt} {ie : Bool} {st d : Status} {v : State}

/-- A checked event list starting at this cut is equivalent on device
observations to running the requests alone against the original input RAM.
Walk-induced table updates stay in the actual result. -/
theorem Frame.observe (h : Frame ram x ie st d v) (q : List Event) :
    let z := ServiceResidentDma.run resident q v.memory
    Ready resident z.1 ∧ (∀ a, Written a → z.1 a = v.memory a) ∧
      ServiceResidentDma.Separated z
        ((ServiceResidentDma.walks q).foldl (ServiceResidentPages.advance resident) v.memory)
        (Hardware.ServiceDma.run (requests q) ram) := by
  obtain ⟨ready,off⟩ := ServiceResidentDma.history h.ready q
  refine ⟨ready,?_,ServiceResidentDma.factor q h.ready (fun _ _ => rfl) h.outer⟩
  intro a wrote
  have ok := ServiceResidentBus.safe_write wrote
  exact off a ok.1 ok.2

/-- Different controller inputs, execution cuts, and intervening walk choices
are allowed. Only the initial exterior and ordered device requests are shared. -/
theorem Frame.separate {ram' x' ie' st' d' v'} {q q' : List Event}
    (h : Frame ram x ie st d v) (g : Frame ram' x' ie' st' d' v')
    (same : AgreeOutside reserved ram ram') (order : requests q = requests q') :
    let a := ServiceResidentDma.run resident q v.memory
    let b := ServiceResidentDma.run resident q' v'.memory
    AgreeOutside reserved a.1 b.1 ∧ a.2 = b.2 := by
  apply ServiceResidentDma.replies h.ready g.ready _ order
  intro a off
  exact (h.outer a off).trans ((same a off).trans (g.outer a off).symm)

/-- Fresh walks in either tenant. No claim of a hit, a TLB flush, or an
implicit walk on every instruction fetch. -/
theorem Frame.mapped (h : Frame ram x ie st d v) (q : List Event) (t : Sys.KBootPages.Tenant)
    (a : Nat) (inside : a < 0x200000 ∨ Scheduler.GP a) :
    ∃ l : X86.Leaf, (ServiceResidentPages.walk resident
      (ServiceResidentDma.run resident q v.memory).1 t a).1 = some l ∧
        l.w ∧ l.u = false ∧ l.frame + a % 4096 = a := by
  rw [(h.observe q).1.kernel t a (by unfold Scheduler.GP at inside; omega)]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  change a / 4096 * 4096 + a % 4096 = a
  omega

#print axioms Frame.observe
#print axioms Frame.separate
#print axioms Frame.mapped
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
