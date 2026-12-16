import FormLang.Architecture.ServiceResidentSharedFactor
import FormLang.Architecture.ServiceResidentFront

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

open Hardware.ServiceDma (Reply)

/-- One CPU reference state, taken at exactly the number of CPU pulses
seen so far. Replaying the event sequence after this prefix yields *every*
active byte, not just the replies or an observational subset. -/
structure Cut (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (q : List Pulse)
    (u : State) (rs : List Reply) (v : State) : Prop where
  path : launch x ie st d (ticks q) = some v
  frame : Nonce.Frame ram x ie st d v
  state : u = install (traffic x q).1 v
  exact : ServiceResidentDma.run resident (events q) v.memory = (u.memory, rs)

variable {ram cpu plan x ie st d q u rs v}

private theorem self_image (h : Nonce.Frame ram x ie st d v) :
    blend v.memory (Prime.image x.m.mem) = v.memory := by
  funext a
  unfold blend
  split
  · rfl
  · next away => exact (h.fixed a (mt safe_write away)).symm

theorem cut (boot : Startup.Run ram cpu plan x) (r : execute x ie st d q = some (u,rs)) :
    ∃ v, Cut ram x ie st d q u rs v := by
  rw [Shared.factor boot] at r
  obtain ⟨v,path,eq⟩ := Option.map_eq_some_iff.mp r
  have f := Nonce.frame boot path
  have ready := Prime.pages boot.armed (Prime.Keeps.refl _)
  have z := Shared.commute v.memory ready (events q)
  rw [self_image f] at z
  cases eq
  exact ⟨v,path,f,rfl,by rw [memory f.path]; exact z⟩

/-- A single checked event updates the *actual* shared RAM, byte for byte.
In particular packing is not a mask that silently drops accessed bits. -/
theorem Cut.writeback (c : Cut ram x ie st d q u rs v) (e : ServiceResidentDma.Event) :
    let m := (ServiceResidentDma.run resident [e] u.memory).1
    (install m u).memory = m := by
  have ready := (ServiceResidentDma.history c.frame.ready (events q)).1
  rw [c.exact] at ready
  intro m
  have eq : (install m u).memory = blend u.memory m := by
    rw [c.state,twice,memory c.frame.path,memory c.frame.path]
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
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
