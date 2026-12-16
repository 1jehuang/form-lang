import FormLang.Architecture.ServiceResidentFabricFactor
import FormLang.Architecture.ServiceResidentFabricView
import FormLang.Architecture.ServiceResidentFabricPrefix

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open Hardware.ServiceDma (Reply)

/-- One CPU reference state, taken at exactly the number of CPU pulses
seen so far. Replaying the event sequence after this prefix yields *every*
active byte, not just the replies or an observational subset. -/
structure Cut (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (q : List Pulse)
    (u : State) (rs : List Reply) (v : State) : Prop where
  path : launch x ie st d (ticks q) = some v
  frame : View ram x ie st d v
  state : u = install (Nonce.Shared.traffic x q).1 v
  exact : ServiceResidentDma.run resident (events q) (memory v) = (memory u, rs)

variable {ram cpu plan x ie st d q u rs v}

private theorem self_image (h : View ram x ie st d v) :
    blend (memory v) (Prime.image x.m.mem) = memory v := by
  funext a
  unfold blend
  split
  · rfl
  · next away => exact (h.fixed a (mt safe_write away)).symm

theorem cut (boot : Startup.Run ram cpu plan x) (r : execute x ie st d q = some (u,rs)) :
    ∃ v, Cut ram x ie st d q u rs v := by
  rw [Fabric.factor boot] at r
  obtain ⟨v,path,eq⟩ := Option.map_eq_some_iff.mp r
  have f := view boot path
  have ready := Prime.pages boot.armed (Prime.Keeps.refl _)
  have z := Nonce.Shared.commute (memory v) ready (events q)
  rw [self_image f] at z
  cases eq
  exact ⟨v,path,f,rfl,by rw [memory_install f.path]; exact z⟩

/-- A single checked event updates the *actual* shared RAM, byte for byte.
In particular packing is not a mask that silently drops accessed bits. -/
theorem Cut.writeback (c : Cut ram x ie st d q u rs v) (e : ServiceResidentDma.Event) :
    let m := (ServiceResidentDma.run resident [e] (memory u)).1
    memory (install m u) = m := by
  have ready := (ServiceResidentDma.history c.frame.ready (events q)).1
  rw [c.exact] at ready
  intro m
  have eq : memory (install m u) = blend (memory u) m := by
    rw [c.state,twice,memory_install c.frame.path,memory_install c.frame.path]
    funext a
    unfold blend
    split <;> rfl
  rw [eq]
  funext a
  unfold blend
  split
  · next h => exact (invariant ready [e] a h).symm
  · rfl

#print axioms cut
#print axioms Cut.writeback

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
