import FormLang.Architecture.ServiceResidentScrub
import FormLang.Architecture.ServiceResidentDma
import FormLang.Architecture.ServiceResidentBusFrame
import FormLang.Architecture.ServiceResidentBusAgree
import FormLang.Architecture.ServiceResidentBusSeparate
import FormLang.Architecture.ServiceResidentBusFirst
import FormLang.Architecture.ServiceResidentBusFaithful

/-! From one projected boot to shared-RAM cleanup. The permitted external
actors during cleanup are sequential resident walks and checked whole device
requests. No scheduling, physical interrupt, or IOMMU guarantee is implicit. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open Backend.X64 ServiceResident ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)

/-- Every schedule uses the original entry registers and memory. The
frontier is fixed before the schedule is chosen, including for failed probes.
External events after completion can proceed, but no further CPU step can. -/
structure Certified (w : XSt) (pc : Nat) (c : Bool) (k : Nat) : Prop extends Mapped w pc c k where
  everyCut : ∀ {ie f q u m rs}, executeAt w pc ie f q = some (u,m,rs) → Frame w k q u m rs
  limit : ∀ ie f, ∃ n t,
    Guard elf (bytes w) (reader f (bytes w)) (startAt w pc ie) (k-10267) c n t ∧
    k-10267+n ≤ k ∧ ∀ q : List Pulse,
      (executeAt w pc ie f q ≠ none ↔ ticks q ≤ k-10267+n) ∧
      (ticks q = k-10267+n → executeAt w pc ie f q = some (merge (traffic w q) t))
  liveOut : ∀ ie q, (executeAt w pc ie faithful q ≠ none ↔ ticks q ≤ k) ∧
    (ticks q = k → executeAt w pc ie faithful q =
      some (final elf w.r c, wipe elf (traffic w q).1, (traffic w q).2))

theorem certify {w pc c k} (p : Mapped w pc c k) : Certified w pc c k := by
  refine ⟨p,fun h => frame p h,?_,?_⟩
  · intro ie f
    obtain ⟨n,t,g,bound,all⟩ := frontier p ie f
    exact ⟨n,t,g,bound,fun q => ⟨(all q).1,(all q).2.1⟩⟩
  · intro ie q
    obtain ⟨ok,eq,_⟩ := faithful_run p ie q
    exact ⟨ok,eq⟩

/-- Online and waiting receipts still carry no terminal execution claim.
For an expired call only the restored byte-table view is mapped. -/
theorem execute (mem : Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, ServiceResidentWitnessElf.Startup.Run mem initialCPU plan x ∧ Raw.Guards (ServiceResidentWitnessElf.Traffic.read elf) ∧
      ∀ inputs status d (limit : Nat), 16*limit < 2^64 →
        ∃ j xs tag, Raw.Receipt mem x inputs status d limit j xs tag ∧ Raw.Samples status limit j xs tag ∧
          Cleanup.ConfirmedFor Certified mem x inputs status j xs tag ∧
          ∀ {other y g k ys q}, Raw.Receipt other y g status d limit k ys q →
            j = k ∧ xs = ys ∧ tag = q := by
  obtain ⟨x,boot,sites,go⟩ := Cleanup.execute mem initialCPU plan
  refine ⟨x,boot,sites,?_⟩
  intro inputs status d limit fits
  obtain ⟨j,xs,tag,r,bound,history,unique⟩ := go inputs status d limit fits
  exact ⟨j,xs,tag,r,bound,history.lift certify,unique⟩

#print axioms certify
#print axioms execute
end FormLang.Architecture.ServiceResidentBus
