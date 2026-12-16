import FormLang.Architecture.ServiceResidentRelayStage
import FormLang.Architecture.ServiceResidentRelayBridge

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
variable {ram c plan x ie st d f n v u}

/-- The first access is justified from the reached decision, not supplied
by the user and not dependent on any future grant or fair port. -/
theorem entry (boot : Startup.Run ram c plan x) (p : Done.launch x ie st d f n = some v) :
    At x ie st d f v := by
  by_cases branched : ∃ s, v = .active s ∧ s.pc = 0x11e4c0
  case neg => exact .front p fun s eq pc => branched ⟨s,eq,pc⟩
  obtain ⟨s,rfl,pc⟩ := branched
  obtain ⟨h,a⟩ := Submit.route_at (q := List.replicate n .cpu) boot (by rw [count]; exact p) pc
  rcases a.route with ⟨b,j,y,t,_,z,_⟩ | ⟨k,t,w,bad,_⟩
  · exact .row z.path.path (.probe z.entry.2.1) a.fixed
  · exact .row bad.path.path (.failure bad.pc bad.ret (bad.endAt f)) a.fixed

theorem earlier (boot : Startup.Run ram c plan x) (p : Done.launch x ie st d f n = some v)
    (off : ∀ s, v = .active s → s.pc ≠ 0x11e4c0) (r : step x ie st d f v = some u) :
    At x ie st d f u := by
  rw [initial_step boot p off] at r
  apply entry (n := n+1) boot
  unfold Done.launch at p ⊢
  rw [Done.runAt_add,p]
  change Done.runAt x ie st d f 1 v = _
  rw [Done.runAt,r]; rfl

#print axioms entry
#print axioms earlier

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
