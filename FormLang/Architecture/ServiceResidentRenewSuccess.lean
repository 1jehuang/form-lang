import FormLang.Architecture.ServiceResidentRenewErase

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
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

theorem success {q : S} (h : Cycle r st d irq k (Notify.post (.scrub q (Done.last q true)))) :
    (Done.last q true).out = some (0xf4,0x10) ∧
    Cleared (Scrub.ram (bytes (machine q)) (Done.last q true).stores) ∧
    (Done.last q true).zf = true ∧ (Done.last q true).df = false ∧ (Done.last q true).ie = false ∧
    (∀ i, i < 16 → (Done.last q true).r i = if i = 0 then 0x10 else if i = 4 then 0x11b020 else 0) ∧
    q.sent = a.out ++ e.bytes nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number ∧
    q.rx = Echo.cursor a+19 ∧ 21973 ≤ k := by
  obtain ⟨ok, out, _, cleared, zf, df, ie, regs, finish⟩ := h.erased
  have yes : ok = true := by
    change some (0xf4, Scrub.codeFor true) = some (0xf4, Scrub.codeFor ok) at out
    cases ok <;> simp [Scrub.codeFor] at out ⊢
  subst ok
  exact ⟨out, cleared, zf, df, ie, regs, finish rfl⟩

#print axioms success

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
