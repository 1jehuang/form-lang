import FormLang.Architecture.ServiceResidentRenewScheduled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {m lo hi : Nat}

theorem Scheduled.missing (p : Scheduled r m s lo hi)
    (no : ¬ Mask.Enough irq s.reads (lo-s.reads-1)) :
    ∃ h q, Mask.Stuck st d irq s h q ∧ q.reads ≤ lo ∧ q.rx = s.rx ∧ q.sent = s.sent := by
  obtain ⟨i,li,quiet,_⟩ := Mask.low_ok p.seen.low
  rw [show lo-s.reads-1 = i by omega] at no
  rcases Mask.gap irq s.reads i with yes | ⟨k,lt,en,absent⟩
  · contradiction
  obtain ⟨q,park,reads⟩ := p.reader.ready.start.stuck
    (fun j l => quiet j (by omega)) en absent d
  exact ⟨_,q,park,by omega,park.consumed,park.path.effect.2.2.1⟩

#print axioms Scheduled.missing

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
