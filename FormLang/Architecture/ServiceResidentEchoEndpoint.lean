import FormLang.Architecture.ServiceResidentEchoRows

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {ram f nonce st d j ops x e a v bank fs t n z}

/-- Successful ACK endpoint in the fixed 64-bit resident projection. -/
theorem Receipt.endpoint (p : Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    z.mask = Scheduler.unmark (x.r 13) e.frame.owner ∧
    z.pc = (if Scheduler.unmark (x.r 13) e.frame.owner = 0 then 0x11eb05 else 0x11e541) ∧
    z.sp = 0x11af90 ∧ z.bp = e.frame.owner ∧ z.r12 = 0x3f8 ∧ (machine z).r 14 = x.r 14 := by
  obtain ⟨sp, _, keep, _, _, _, small⟩ := before p.sent
  obtain ⟨ready, _, mask, owner, _⟩ := prepared p.sent
  rw [owner] at small
  have clear : (cleared (source (Transmit.machine t) t.sent)).mask =
      Scheduler.unmark (x.r 13) e.frame.owner := by
    change update ((Transmit.machine t).r 13) (complement (sh ((Transmit.machine t).r 5))) = _
    rw [mask, owner, change p.live.1 small]
  refine ⟨(by rw [p.ack.mask, ite_eq_left rfl, clear]), ?_, p.ack.stack.trans sp, p.ack.owner.trans owner,
    p.ack.port.trans ready.port, ?_⟩
  · rw [p.ack.pc, target, ite_eq_left rfl]
    rw [clear, destination, Nat.mod_eq_of_lt (Scheduler.unmark_bound p.live.1 e.frame.owner)]
  · change z.base.r 14 = _
    rw [p.ack.path.frame.2.1]
    exact keep

theorem Receipt.branch (p : Receipt ram f nonce st d j ops x e a v bank fs t n z)
    {last start cs es y xs log control service i}
    (s : Issue.Sweep ram f nonce last start cs es y xs log control service)
    (row : es[i]? = some e) (cpu : xs[i]? = some x) :
    (z.pc = 0x11eb05 ↔ i+1 = es.length) ∧ (z.pc = 0x11e541 ↔ i+1 ≠ es.length) := by
  rw [p.endpoint.2.1]
  simp [Echo.atIndex s row cpu]

#print axioms Receipt.endpoint
#print axioms Receipt.branch
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
