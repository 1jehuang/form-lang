import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Bank)
open BootByteWalk (Bytes)

variable {ram : Bytes} {origin : XSt} {st data : ServicePilotWirePoll.Status}
  {v s t : Enroll.S} {header : Sys.KResident.Header} {batch : Sys.KResident.Batch} {j i : Nat}
  {f : Controller.Inputs} {rows : List Circulate.Row} {last : Circulate.End} {row : Circulate.Row}

theorem at_batch {idx n bank}
    (r : Circulate.BatchRun ram origin header f idx n bank s st data batch j t v rows last)
    {u : Bank} (same : ∀ l, l < 16 → bank l = u l) (hit : rows[i]? = some row) :
    Bootstrap.Occurrence ram origin header f st data n u (rows.map Circulate.Row.entry) i row.entry row := by
  obtain ⟨source, a⟩ := (r.path.atIndex hit).2
  have src := a.source
  subst source
  refine ⟨rfl, ⟨_, a⟩, ?_⟩
  have hist := (r.path.atBank hit).1
  have pref := congrArg (List.take i) r.path.prefix.1
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at pref
  rw [← pref] at hist
  exact Roundtrip.rebase hist
    (fun e he => (Roundtrip.enabled r e (List.mem_of_mem_take he)).1)
    (fun k hk => (Repeat.account idx n bank hk).trans (same k hk))

#print axioms at_batch

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
