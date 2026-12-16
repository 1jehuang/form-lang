import FormLang.Architecture.ServiceResidentSubmitTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)
/-- Immediate status fixes the header and both mask cursors before any interrupt choice. -/
theorem fast {ram cpu plan x f d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x)
    (a : Done.Bus.Search ram x f (fun _ => 0x21) d j h (b::bs) t u n p lo hi) :
    p.reads = 30 + 16*h.accounts.length ∧ lo = p.reads+1 ∧ hi = lo+1 := by
  have hit : (0x21 : UInt8) &&& 0x1e = 0 ∧ (0x21 : UInt8) &&& 1 ≠ 0 := by decide
  refine ⟨?_, (a.check.seen.low.unique (ok := true) ?_).1, (a.check.seen.high.unique (ok := true) ?_).1⟩
  · have start := a.header.start
    obtain ⟨_,_,_,r⟩ := ServiceResident.Raw.run boot.armed f (fun _ => 0x21) d 0 (by decide)
    have set := Prime.setup boot
    rcases Enroll.linked boot set r (Nonce.linked boot set r) with
      ⟨_,_,bad⟩ | ⟨g,v,rest,other,_,_,walk⟩
    · exact (bad.not_started start).elim
    obtain ⟨rfl,rfl⟩ := start.unique other
    obtain ⟨hello,nonce⟩ := Nonce.now h.nonce
    exact (walk.unique ((hello.append nonce).append (Enroll.immediate start.valid))).1
  all_goals exact Traffic.ready (n := 0) (fun _ lt => by omega) hit (fun _ => by decide)

/-- Minimum projected instruction count through submission, not hardware timing. -/
theorem fastest {ram cpu plan x f d j h b bs t u n p lo hi v k}
    (boot : Startup.Run ram cpu plan x)
    (a : Done.Bus.Search ram x f (fun _ => 0x21) d j h (b::bs) t u n p lo hi)
    (o : Opening ram x h b (fun _ => 0x21) d v k) (cursor : v.reads = hi) :
    elapsed h b p lo hi k = 2115 + 234*h.accounts.length + work b.packets := by
  obtain ⟨header, mask⟩ := fast boot a
  obtain ⟨_, env⟩ := Traffic.uniform (ServicePilotWirePoll.immediate 0) v.reads
    (receive (packets b.packets))
  obtain ⟨run, _, bound⟩ := env.progress (by decide)
  rw [← (o.status.unique run).1, Traffic.budget_eq, Traffic.receive_fixed, cursor] at bound
  simp only [receive, List.length_map, Nat.sub_zero] at bound
  unfold elapsed
  rw [a.header.start.latency.2.2.mpr header, a.check.cost.2.1.mpr mask]
  unfold price
  omega

#print axioms fast
#print axioms fastest

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
