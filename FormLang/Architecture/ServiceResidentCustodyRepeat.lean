import FormLang.Architecture.ServiceResidentCustodySupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

/-- Independent volatile realizations do not authorize a second debit. -/
theorem repeatable {b : Visit} {a z} (ok : b.run a = some z) {tape : Stream.Trace}
    (cast : Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some tape)
    (used : owned b.slot tape.entries ≠ []) (p : Nat) :
    Complete b tape ∧ Supplied [.boot b,.boot b] (owned b.slot tape.entries ++ owned b.slot tape.entries) ∧
    replay p a [.boot b,.boot b] = none := by
  obtain ⟨h,m,u,n,start,old,approved,_⟩ := Visit.run_iff.mp ok
  obtain ⟨bs,t,v⟩ := Grant.verify start approved
  have eq := cast
  rw [(start_iff.mp start).2.1, v.forecast] at eq
  cases eq
  have full : Complete b tape := by
    cases bs with
    | nil =>
      have empty : ∀ {i o es w}, Sys.KResident.Session i o h [] es w → es = [] := by
        intro i o es w s
        cases s with | run _ trace => cases trace; rfl
      exact False.elim (used (by rw [empty v.run]; rfl))
    | cons => exact complete start v
  have once := Supplied.boot cast (.inr full) .nil
  rw [List.append_nil] at once
  refine ⟨full, .boot cast (.inr full) once, ?_⟩
  have cut : b.received tape.input := ⟨tape,[],cast,(List.append_nil _).symm⟩
  have ch := Charged.boot cut .nil
  rw [List.append_nil, Grant.issued v.run] at ch
  have one : replay p a [.boot b] = some z := by
    simp [replay, List.foldlM, Grant.Restart.advance, ok]
  exact Grant.Restart.rollback one ch used start old []

#print axioms repeatable

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
