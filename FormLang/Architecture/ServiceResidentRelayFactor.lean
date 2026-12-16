import FormLang.Architecture.ServiceResidentRelayNext
import FormLang.Architecture.ServiceResidentRelayNatural
import FormLang.Architecture.ServiceResidentRelayView
import FormLang.Architecture.ServiceResidentRelaySchedule
import FormLang.Architecture.ServiceResidentRelayLatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
variable {ram c plan x ie st d f q u rs v}

/-- The CPU reference and the device sequence may be projected independently,
including when the next tick would be blocked. No schedule split is an input. -/
theorem factor (boot : Startup.Run ram c plan x) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) : execute x ie st d f q =
    (launch x ie st d f (ticks q)).map (Done.Bus.merge (Nonce.Shared.traffic x q)) := by
  have path := evolve (x := x) (ie := ie) (st := st) (d := d) (f := f)
    (At x ie st d f) (fun a => a.next boot) (fun a => a.law boot) (fun a => (a.view boot).2.1)
    (at_start x ie st d f) (Prime.pages boot.armed (.refl _)) q
  have eq : install (Prime.image x.m.mem) (Done.Bus.beginAt x) = Done.Bus.beginAt x :=
    congrArg (fun t => State.before (.prior t)) (Nonce.Shared.start_eq boot)
  rw [eq] at path
  exact path

structure Cut (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply)
    (q : List Pulse) (u : State) (rs : List Hardware.ServiceDma.Reply) (v : State) : Prop where
  path : launch x ie st d f (ticks q) = some v
  phase : At x ie st d f v
  state : Submit.Exposure ram x q v u rs
  effect : Done.reads u = Done.reads v ∧ Done.cursor u = Done.cursor v ∧
    Done.Bus.sent u = Done.Bus.sent v ∧ latch u = latch v ∧ Done.Bus.erased u = Done.Bus.erased v
  done : Terminal u ↔ Terminal v

theorem cut (boot : Startup.Run ram c plan x) (r : execute x ie st d f q = some (u,rs)) :
    ∃ v, Cut ram x ie st d f q u rs v := by
  rw [factor boot] at r
  obtain ⟨v,path,eq⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have phase := reached boot path
  obtain ⟨fixed,map,_⟩ := phase.view boot
  obtain ⟨run,ready,same,sep⟩ := Submit.post_observe boot fixed map q
  obtain ⟨order,le,actual⟩ := phase.actual boot (Nonce.Shared.traffic x q).1
  exact ⟨v,path,phase,⟨rfl,rfl,run,ready,same,sep,order,le,actual⟩,effect _ v,terminal _ v⟩

#print axioms factor
#print axioms cut

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
