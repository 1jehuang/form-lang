import FormLang.Architecture.ServiceResidentRenewScheduled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem count {input output h rounds es u i e}
    (ok : Sys.KResident.Session input output h rounds es u)
    (atI : es[i]? = some e) (last : i+1 = es.length) :
    e.number = es.length ∧ e.number = u.count ∧ e.number < 2^64 := by
  obtain ⟨len, bound, order⟩ := ok.numbers
  have eq := congrArg (fun xs : List Nat => xs[i]?) order
  have lt : i < (List.range' 1 es.length).length := by simp; omega
  simp only [List.getElem?_map, atI, Option.map_some, List.getElem?_eq_getElem lt,
    List.getElem_range', Nat.one_mul, Option.some.injEq] at eq
  omega

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {m lo hi : Nat}

theorem Scheduled.streams {input output h rounds es u0} (p : Scheduled r m s lo hi)
    (ok : Sys.KResident.Session input output h rounds es u0)
    (layout : ops = Traffic.schedule h rounds) (num : e.number = u0.count) :
    s.rx+2 = input.length ∧ s.sent ++ Sys.KResident.done u0.count = output := by
  have order := Traffic.ordered ok
  constructor
  · rw [p.rx, layout, order.rx]
  · rw [← num, p.sent, layout, order.tx]

#print axioms count
#print axioms Scheduled.streams

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
