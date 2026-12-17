import FormLang.Architecture.ServiceResidentRefillTotal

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
theorem sleeping (old : Notify.Cycle r u w k (.send s))
    (ready : Renew.Reader ram origin h.nonce e a bank s) (idle : Mask.Forever u w irq s) (ie : Bool) (i : Nat) :
    ∃ q, drive origin ie u w irq (k+i) (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.prior (Notify.post (.active q))) ∧
      Mask.Path u w irq i s q ∧ ¬ Done.Terminal (.active q) := by
  obtain ⟨q, run, rest⟩ := Renew.sleeping old ready idle ie i
  obtain ⟨_, eq, _, _, path⟩ := blocked old ready (.inl idle) (prior run)
  cases Option.some.inj (path.symm.trans run)
  exact ⟨q, (prior run).trans (congrArg some eq), rest⟩

theorem halted (old : Notify.Cycle r u w k (.send s))
    (ready : Renew.Reader ram origin h.nonce e a bank s) (park : Mask.Stuck u w irq s m y) (ie : Bool) :
    drive origin ie u w irq (k+m) (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.prior (Notify.post (.active y))) ∧
    (∀ i, k+m < i → drive origin ie u w irq i (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = none) ∧
    ¬ Done.Terminal (.active y) := by
  obtain ⟨run, stop, off⟩ := Renew.halted old ready park ie
  obtain ⟨_, eq, _, _, path⟩ := blocked old ready (.inr ⟨m, y, park⟩) (prior run)
  cases Option.some.inj (path.symm.trans run)
  refine ⟨(prior run).trans (congrArg some eq), ?_, off⟩
  intro i hi
  cases step : drive origin ie u w irq i (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) with
  | none => rfl
  | some ph =>
    obtain ⟨_, _, _, _, later⟩ := blocked old ready (.inr ⟨m, y, park⟩) step
    rw [stop i hi] at later
    contradiction

#print axioms sleeping
#print axioms halted
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
