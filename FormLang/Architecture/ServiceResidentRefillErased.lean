import FormLang.Architecture.ServiceResidentRefillExecute
import FormLang.Architecture.ServiceResidentRenewErase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}
open ServiceResidentWipe
variable {base : S} {scrub : Scrub.S}

theorem Cycle.erased (p : Cycle (h := h) r u w irq m ph)
    (out : ph = .prior (Notify.post (.scrub base scrub)) ∨ ph = .read (.scrub base scrub)) :
    ∃ ok, scrub.out = some (0xf4,Scrub.codeFor ok) ∧
      Cleared (Scrub.ram (bytes (machine base)) scrub.stores) ∧
      scrub.zf = true ∧ scrub.df = false ∧ scrub.ie = false ∧
      (∀ q, q < 16 → scrub.r q = if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0) ∧
      (ok = true → ph = .prior (Notify.post (.scrub base scrub)) ∧
        base.sent = a.out ++ e.bytes h.nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number ∧
        base.rx = Echo.cursor a+19 ∧ 21973 ≤ m) := by
  rcases out with rfl | rfl
  · cases p with
    | prior q =>
      obtain ⟨ok, result, _, zero, zf, df, ie, regs, success⟩ := q.erased
      exact ⟨ok, result, zero, zf, df, ie, regs, fun yes => ⟨rfl, success yes⟩⟩
  · cases p with
    | refill _ outcome =>
      generalize he : Done.State.scrub base scrub = terminal at outcome
      cases outcome with
      | probe _ => contradiction
      | abort _ bad =>
        cases he
        have ep := bad.endAt irq
        exact ⟨false, ep.out, ep.zero, ep.flags.1, ep.flags.2.1, ep.flags.2.2, ep.registers, by simp⟩

#print axioms Cycle.erased

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
