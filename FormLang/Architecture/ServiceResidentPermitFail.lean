import FormLang.Architecture.ServiceResidentPermitDenied
import FormLang.Architecture.ServiceResidentPermitBits
import FormLang.Architecture.ServiceResidentPermitLive
import FormLang.Architecture.ServiceResidentPermitInput
import FormLang.Architecture.ServiceResidentRenewErase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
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
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

theorem rejected (permit : Has enabled x e) (lit : Renew.Literal x.m.mem)
    (prior : Notify.Cycle r u w m (.send s)) (sample : Sample u w irq s lo hi)
    {i : Nat} (row : i ∈ Sys.KResident.owners (requested a w)) (no : i ∉ Sys.KResident.owners enabled) :
    ∃ q, Renew.Cycle r u w irq (m+Mask.acceptedCost (lo-s.reads) (hi-lo)+20532)
      (Notify.post (.scrub q (Done.last q false))) ∧ q.reads = hi ∧ q.rx = Echo.cursor a + 19 ∧
      q.sent = s.sent ∧ (Done.last q false).out = some (0xf4,0x11) ∧
      Cleared (Scrub.ram (bytes (machine q)) (Done.last q false).stores) := by
  have rd := Renew.reader r lit prior
  have bad := (denied_iff a w enabled).mpr ⟨i, row, no⟩
  rw [← Sample.offset rd w] at bad
  obtain ⟨q, dec, pc, ax, reads, rx, sent⟩ :=
    sample.deny rd.ready ((live prior).trans permit) bad
  have run := Renew.Cycle.later prior rd dec
  simp only [Done.extra, Done.finalState, pc, ax, ite_true, Nat.add_assoc] at run
  obtain ⟨_, _, _, cleared, _⟩ := run.erased
  refine ⟨q, ?_, reads, ?_, sent, rfl, cleared⟩
  · rw [Nat.add_assoc]
    exact run
  · rw [rx, rd.rx]

#print axioms rejected

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
