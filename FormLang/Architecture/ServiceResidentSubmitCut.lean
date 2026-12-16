import FormLang.Architecture.ServiceResidentSubmitObserve
import FormLang.Architecture.ServiceResidentSubmitFixed
import FormLang.Architecture.ServiceResidentSubmitTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- Ordered device observations at a fixed 64-bit resident projection. -/
structure Cut (ram : BootByteWalk.Bytes) (x : XSt) (q : List Pulse) (u v : S)
    (rs : List Hardware.ServiceDma.Reply) : Prop where
  state : v = overlay (Nonce.Shared.traffic x q).1 u
  device : ServiceResidentDma.run resident (events q) (Prime.image u.base.m.mem) =
    (Prime.image v.base.m.mem, rs)
  ready : ServiceResidentPages.Ready resident (Prime.image v.base.m.mem)
  retained : ∀ a, Written a → Prime.image v.base.m.mem a = Prime.image u.base.m.mem a
  isolated : ServiceResidentDma.Separated (Prime.image v.base.m.mem, rs)
    ((ServiceResidentDma.walks (events q)).foldl (ServiceResidentPages.advance resident)
      (Prime.image u.base.m.mem))
    (Hardware.ServiceDma.run (ServiceResidentDma.requests (events q)) ram)

theorem cut {ram cpu plan x} (boot : Startup.Run ram cpu plan x) {s : S}
    (fixed : Enroll.Fabric.Fixed x s) (q : List Pulse) :
    let z := Nonce.Shared.traffic x q
    Cut ram x q s (overlay z.1 s) z.2 := by
  obtain ⟨device, ready, retained, isolated⟩ := observe boot fixed q
  exact ⟨rfl, device, ready, retained, isolated⟩

variable {ram x q u v rs} {st d : Status}

theorem Cut.halted (c : Cut ram x q u v rs) (e : stopped u.pc) (p : List Pulse) :
    mixed st d p v ≠ none ↔ ticks p = 0 := by
  apply Submit.halted c.ready
  rw [c.state]
  exact e

/-- The cut already installed the projection, so even an empty suffix merges. -/
theorem Cut.external (c : Cut ram x q u v rs) {p : List Pulse} (z : ticks p = 0) :
    mixed st d p v = some (merge (ServiceResidentDma.run resident (events p)
      (Prime.image v.base.m.mem)) v) := by
  cases p with
  | nil =>
    apply emptyMergeIff.mpr
    rw [c.state, image, twice, absorb]
  | cons => exact externalOnly c.ready z

#print axioms cut
#print axioms Cut.halted
#print axioms Cut.external
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
