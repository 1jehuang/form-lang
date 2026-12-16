import FormLang.Architecture.ServiceResidentReuseVisit

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

private theorem One.run {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    b.run a = some z := by
  obtain ⟨h,i,_,_,u,n,_,_,_,start,found,approved,_,last,_⟩ := o
  exact Visit.run_iff.mpr ⟨h,i,u,n,start,found,approved,last⟩

theorem One.forecast {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    ∃ t, Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some t ∧
      es = owned b.slot t.entries := by
  obtain ⟨_,_,_,t,_,_,_,_,_,start,_,_,verified,_,entries,_⟩ := o
  refine ⟨t,?_,entries⟩
  rw [(start_iff.mp start).2.1, verified.forecast]

/-- The full projected input is an admissible receive cut. -/
theorem One.received {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    ∃ rx, b.received rx ∧ es = owned b.slot (Charge.ledger rx) := by
  obtain ⟨_,_,_,t,_,_,_,_,_,start,_,_,verified,_,entries,_⟩ := o
  refine ⟨t.input,⟨t,[],?_,(List.append_nil _).symm⟩,?_⟩
  · rw [(start_iff.mp start).2.1, verified.forecast]
  · rw [Grant.issued verified.run, entries]

theorem One.unique {w ram b a z m rs es w2 ram2 a2 z2 m2 rs2 es2}
    (o : One w ram b a z m rs es) (o2 : One w2 ram2 b a2 z2 m2 rs2 es2) :
    a = a2 ∧ z = z2 ∧ es = es2 := by
  obtain ⟨first,last⟩ := Visit.fixed o.run o2.run
  obtain ⟨t,p,e⟩ := o.forecast
  obtain ⟨t2,p2,e2⟩ := o2.forecast
  cases Option.some.inj (p.symm.trans p2)
  exact ⟨first,last,e.trans e2.symm⟩

#print axioms One.received
#print axioms One.forecast
#print axioms One.unique

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
