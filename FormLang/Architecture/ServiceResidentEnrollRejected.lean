import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

/-- An interrupted header or zero mask ends in refusal after exactly the observed prefix. -/
theorem declined {ram x p st d u r h i b j ok ys k v} (g : good h)
    (read : Nonce.Result (Prime.arrive x p) u st d i b true 8 h.nonce r)
    (high : b ≤ 15000000)
    (prior : ∀ ie, Nonce.Timeline x ie st d (1512 + 8*b) (.intake p r))
    (walk : Traffic.Walk st b (payload h) j ok ys)
    (a : Result ram x p st d r h j ok ys k v) (bad : ok = false ∨ h.enabled = 0) :
    ∃ n t, Failure x st d j (Traffic.send Hello.bytes ++ Traffic.receive (putLE 8 h.nonce) ++ ys)
      .rejected n t := by
  have nz : h.nonce ≠ 0 := g.elim (fun valid => valid.nonce) (fun zero => zero.1)
  have pc := (read.next rfl nz).1
  have refused := (a.reject bad).2
  have eq := read.count.1
  subst b
  refine ⟨1512 + 8*r.reads + k + 20523, .refusal v (Scrub.final resident (machine v).r false),
    rfl, (a.charged high g walk).2 bad, a.count.1, ?_, ?_,
    fun ie => (rejected (continued (prior ie) pc a.path) refused).1,
    machine v, rfl, refused.caller, refused.scrub⟩
  · simpa [cursor, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream,
      putLE_length] using a.count.2.1
  · simpa [State.sent, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream]
      using a.count.2.2

#print axioms declined

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
