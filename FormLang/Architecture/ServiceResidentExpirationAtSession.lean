import FormLang.Architecture.ServiceResidentExpirationAtBatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Bank)
open BootByteWalk (Bytes)
open Roundtrip (Leg records)
open Circulate (Row)

variable {ram : Bytes} {origin : XSt} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply}
  {header : Sys.KResident.Header} {i : Nat} {f : Controller.Inputs} {rows : List Row}
  {legs : List Leg} {dst : Roundtrip.Result} {row : Row}

private theorem at_turn {p k m} (r : Roundtrip.Turn ram origin header f st data irq p rows k m dst)
    {u : Bank} (same : ∀ l, l < 16 → p.bank l = u l) (hit : rows[i]? = some row) :
    Bootstrap.Occurrence ram origin header f st data p.count u (rows.map Row.entry) i row.entry row := by
  cases r with
  | served _ run _ => exact at_batch run same hit
  | _ => simp at hit

theorem at_session {p : Roundtrip.Port} (r : Roundtrip.Session ram origin header f st data irq p legs dst)
    {u : Bank} (same : ∀ l, l < 16 → p.bank l = u l) (hit : (legs.flatMap Leg.rows)[i]? = some row) :
    Bootstrap.Occurrence ram origin header f st data p.count u (records legs) i row.entry row := by
  induction r generalizing u i with
  | nil => simp at hit
  | last _ turn _ =>
    simp only [records, List.flatMap_cons, List.flatMap_nil, List.append_nil, Leg.entries] at hit ⊢
    exact at_turn turn same hit
  | @more p rows k m q xs dst _ turn _ ih =>
    change (rows ++ xs.flatMap Leg.rows)[i]? = some row at hit
    by_cases lt : i < rows.length
    · rw [List.getElem?_append_left lt] at hit
      exact (at_turn turn same hit).left (by simpa using lt) (records xs)
    · have le := Nat.le_of_not_gt lt
      rw [List.getElem?_append_right le] at hit
      obtain ⟨t, hist, next⟩ := turn.history same
      obtain ⟨count, agree⟩ := next q rfl
      rw [← count] at hist
      have joined := (ih agree hit).right hist
      rw [List.length_map, Nat.add_sub_of_le le] at joined
      exact joined

#print axioms at_session

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
