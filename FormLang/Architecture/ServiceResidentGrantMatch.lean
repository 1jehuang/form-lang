import FormLang.Architecture.ServiceResidentGrantRate

/-! Chronological lane agreement. Keep whole packets, not just tickets, costs or
results. A silent successor may charge the host, but is not an issued grant. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open Sys.KService (Account)

/-- Issued entries are paired in order with actual eligible jobs. The
post-state is required at *each* response, including a missing last ACK. -/
inductive Matched : Account → List Entry → List Job → Prop where
  | nil (a) : Matched a [] []
  | cons {a e es j js} (before : j.a = a) (packet : e.frame = j.f)
      (balance : e.post = j.after) (bill : e.charge = price j.q)
      (spent : Sys.KServiceLedger.tickets e.response = 1)
      (rest : Matched j.after es js) : Matched a (e::es) (j::js)

theorem Matched.rows {a es js} (m : Matched a es js) :
    es.map Entry.frame = js.map Job.f ∧ es.map Entry.post = js.map Job.after ∧
    es.map Entry.charge = js.map (fun j => price j.q) ∧
    (es.map fun e => Sys.KServiceLedger.tickets e.response).sum = es.length := by
  induction m with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons _ packet balance bill spent _ ih =>
    obtain ⟨frames,posts,bills,tickets⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.length_cons, packet, balance,
      bill, spent, frames, posts, bills, tickets, Nat.add_comm 1, and_self]

#print axioms Matched.rows
end FormLang.Architecture.ServiceResident.Grant
