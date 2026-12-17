import FormLang.Architecture.ServiceResidentCustodyPosition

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

theorem floor {ram origin h f st d n s es first x io rows out} {i : Nat} {row : Row}
    (p : Circulate.Chain ram origin h f st d n s es first x io rows out)
    (hit : rows[i]? = some row) : row.io.rx ≤ Conform.lastRx out := by
  have bound := Conform.chain_rx p
  induction p generalizing i with
  | done | full => simp at hit
  | refused =>
    have mem := List.mem_of_getElem? hit
    simp only [List.mem_singleton] at mem
    subst row
    exact bound
  | more _ tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst row
      exact bound
    | succ i => exact ih (i := i) hit (Conform.chain_rx tail)

#print axioms floor

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
