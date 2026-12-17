import FormLang.Architecture.ServiceResidentRenewCycle
import FormLang.Architecture.ServiceResidentRenewState
import FormLang.Architecture.ServiceResidentRenewBounds
import FormLang.Architecture.ServiceResidentNotifyErase
import FormLang.Architecture.ServiceResidentNotifyBounds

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
theorem Cycle.erased {base wipe} (q : Cycle r u w irq k (Notify.post (.scrub base wipe))) :
    ∃ ok, wipe.out = some (0xf4,Scrub.codeFor ok) ∧
    Scrub.ram (bytes (machine base)) wipe.stores = ServiceResidentWipe.wipe resident (bytes (machine base)) ∧
    Cleared (Scrub.ram (bytes (machine base)) wipe.stores) ∧
    wipe.zf = true ∧ wipe.df = false ∧ wipe.ie = false ∧
    (∀ q, q < 16 → wipe.r q = if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0) ∧
    (ok = true → base.sent = a.out ++ e.bytes nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number ∧ base.rx = Echo.cursor a+19 ∧ 21973 ≤ k) := by
  generalize he : Done.State.scrub base wipe = terminal at q
  cases q with
  | wire prior =>
    cases he
    obtain ⟨out, mem, zero, zf, df, ie, regs⟩ := prior.erased
    exact ⟨false, out, mem, zero, zf, df, ie, regs, by simp⟩
  | @later m s h t prior reader p =>
    unfold Done.finalState at he
    split at he
    · rename_i pc
      obtain ⟨ok, endp, success⟩ := p.result.2 pc
      have flag : decide (t.ax = 1) = ok := by rw [endp.result]; cases ok <;> rfl
      rw [flag] at he
      cases he
      refine ⟨ok, endp.out, endp.wiped, endp.zero, endp.flags.1, endp.flags.2.1,
        endp.flags.2.2, endp.registers, fun yes => ?_⟩
      obtain ⟨sent, _, rx⟩ := success yes
      refine ⟨by rw [sent, reader.sent], by rw [rx, reader.rx], ?_⟩
      have lo := prior.bounds.2.2.2.2 rfl
      have charge := p.bound.2.1 pc (by rw [endp.result, yes]; rfl)
      rw [Done.extra, ite_eq_left pc, flag, yes, show Scrub.cost true = 20524 by rfl]
      omega
    · contradiction

#print axioms Cycle.erased

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
