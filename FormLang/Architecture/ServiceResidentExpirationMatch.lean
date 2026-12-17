import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KResident (Entry)
open BootByteWalk (Bytes)
open ServiceResident.Grant Conform

variable {ram : Bytes} {origin : XSt} {st data : ServicePilotWirePoll.Status}
  {header : Sys.KResident.Header} {i : Nat} {f : Controller.Inputs}
  {dst : Roundtrip.Result} {row : Circulate.Row}
  {old fresh : Sys.KResident.Review.Book} {visits : List Sys.KResident.Review.Exchange}
  {bs : List Sys.KResident.Batch} {state : Sys.KResident.State} {tape : Sys.KResident.Stream.Trace}

/-- Keep the given occurrence while matching its owner's reservation by rank. -/
theorem match_row {actual : List Entry}
    (atRow : Bootstrap.Occurrence ram origin header f st data 0
      (Sys.KResident.bank header.accounts) actual i row.entry row)
    (hit : actual[i]? = some row.entry)
    (cert : Conform.Receipt header old visits state fresh bs tape data actual dst) :
    ∃ grant, Conform.Authorized ram origin header f st data old fresh bs actual i row.entry row grant := by
  obtain ⟨records, paid, lane, charged, _, _⟩ := lanes cert.verified cert.issued row.entry.frame.owner
  obtain ⟨job, atJob, packet, post, bill, one⟩ := paid_at charged hit
  obtain ⟨initial, sel, debitEq, pub⟩ := debit atRow post bill one
  obtain ⟨cancel, run⟩ := decision atRow packet sel
  exact ⟨job, atRow, ⟨records, paid, lane, charged, atJob⟩, packet, post, bill, one,
    initial, sel, debitEq, pub, cancel, run⟩

#print axioms match_row

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
