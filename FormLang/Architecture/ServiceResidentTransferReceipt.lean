import FormLang.Architecture.ServiceResidentTransferCut
import FormLang.Architecture.ServiceResidentTransferInvoice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
open Sys.KResident (Entry)

/-- One gate-to-entry or gate-to-response execution. The register and
memory state at the last issue instruction is w. On the paid edge b is
the *returned* CPU, distinct from the reached callee in dst. -/
structure Receipt (ram : BootByteWalk.Bytes) (dev : Preemption.Device) (x : XSt)
    (e : Entry) (z y w b : XSt) (j : Nat) (dst : S) : Prop where
  selected : Gate.Accepted z x e.frame.owner
  admission : Issue.Execution x e y w
  full : drive (elapsed x e) (Gate.entry z) = some dst
  terminal : exit dst.pc
  invoke : ∀ q, Issue.choice x e = .run q →
    dst.pc = 0x10040f ∧ Entered ram dev e q w dst.cpu b j
  skipped : (¬∃ q, Issue.choice x e = .run q) → dst = ⟨0x11e80a,w⟩ ∧ b = w ∧ j = 0
  lower : 34 ≤ elapsed x e
  upper : elapsed x e ≤ 1420
  peak : elapsed x e = 1420 ↔ ∃ q, Issue.choice x e = .run q ∧ q.code.length = 256
  paid : ∀ q, Issue.choice x e = .run q → elapsed x e = 127 + ServiceResidentStage.cost q.code.length
  unpaid : (¬∃ q, Issue.choice x e = .run q) → elapsed x e = Issue.elapsed x e ∧ elapsed x e < 127
  counted : elapsed x e + remainder e = Issue.elapsed x e + j

theorem receipt {ram f nonce n s t fs x e z y w b j}
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) (g : Gate.Accepted z x e.frame.owner) :
    ∃ dst, Receipt ram (f n) x e z y w b j dst := by
  obtain ⟨lo,hi,peak,paid,skip⟩ := charge a.issue (fun q eq => (a.entered.2.2.2 q eq).small)
  have bill := (invoice a).1
  by_cases ok : ∃ q, Issue.choice x e = .run q
  · obtain ⟨q,h⟩ := ok
    obtain ⟨c,run,entered⟩ := paid_entry a g h
    refine ⟨_,g,a.issue,run,Or.inl rfl,?_,fun no => (no ⟨q,h⟩).elim,lo,hi,peak,paid,skip,bill⟩
    intro q' h'
    rw [h] at h'
    cases h'
    exact ⟨rfl,entered⟩
  · obtain ⟨run,same,zero⟩ := early a g ok
    exact ⟨_,g,a.issue,run,Or.inr rfl,fun q h => (ok ⟨q,h⟩).elim,
      fun _ => ⟨rfl,same,zero⟩,lo,hi,peak,paid,skip,bill⟩

#print axioms receipt

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
