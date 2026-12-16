import FormLang.Architecture.ServiceResidentRelayEntry
import FormLang.Architecture.ServiceResidentRelayPacket
import FormLang.Architecture.ServiceResidentRelayBack

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
variable {ram c plan x ie st d f v u}

theorem At.next (a : At x ie st d f v) (boot : Startup.Run ram c plan x)
    (r : step x ie st d f v = some u) : At x ie st d f u := by
  cases a with
  | front path off => exact earlier boot path off r
  | back path pc fx map => exact back_next path pc fx map r
  | @wipe s w live =>
    change Done.stepAt x ie st d f (.scrub s w) = _ at r
    rw [Done.stepAt] at r
    obtain ⟨w',eq,rfl⟩ := Option.map_eq_some_iff.mp r
    apply At.wipe
    exact live.next boot (by rw [Done.stepAt,eq]; rfl)
  | @row n s t path endAt fx =>
    cases n with
    | succ n =>
      obtain ⟨acc,y,e,rest⟩ := path
      rw [packet_step acc,e] at r
      cases r
      have one : Submit.Trail st d 1 s y := ⟨acc,y,e,rfl⟩
      exact .row rest endAt (one.fixed fx)
    | zero =>
      obtain rfl : s = t := path
      cases endAt with
      | probe pc => rw [end_step pc] at r; contradiction
      | failure _ tr done => exact back_next tr done.pc fx done.map r

theorem at_start (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) :
    At x ie st d f (Done.Bus.beginAt x) := .front (n := 0) rfl (by intro _ h; contradiction)

theorem reached {n} (boot : Startup.Run ram c plan x) (p : launch x ie st d f n = some v) :
    At x ie st d f v := by
  induction n generalizing v with
  | zero => cases p; exact at_start x ie st d f
  | succ n ih =>
    unfold launch at p
    rw [cpu_add] at p
    obtain ⟨t,e,r⟩ := Option.bind_eq_some_iff.mp p
    rw [cpu] at r
    obtain ⟨w,j,eq⟩ := Option.bind_eq_some_iff.mp r
    cases eq
    exact (ih e).next boot j

#print axioms At.next
#print axioms at_start
#print axioms reached

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
