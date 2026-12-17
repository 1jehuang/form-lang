import FormLang.Architecture.ServiceResidentIssueMemory
import FormLang.Architecture.ServiceResidentIssueOccurrence
import FormLang.Architecture.ServiceResidentIssueCost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

/-- Exact cuts of the fixed 64-bit resident projection, including its memory frame. -/
theorem Occurrence.cuts {ram f nonce x e} (o : Occurrence ram f nonce x e) :
    ∃ z n s t fs y w b j, Gate.Accepted z x e.frame.owner ∧
      Settled ram f nonce n s t fs x e y w b j ∧
      34 ≤ elapsed x e ∧ elapsed x e ≤ 127 ∧
      (elapsed x e = 127 ↔ ∃ q, choice x e = .run q) ∧
      ∀ k, (drive k (Gate.entry z) ≠ none ↔ k ≤ elapsed x e) ∧
        (∀ v, drive k (Gate.entry z) = some v →
          drive (elapsed x e - k) v = some ⟨target (choice x e), w⟩ ∧
          (k < 17 → v.cpu.m.mem = z.m.mem) ∧
          (17 ≤ k → ∀ a, Away e.frame.owner a → v.cpu.m.mem a = x.m.mem a)) := by
  obtain ⟨n, s, t, fs, y, w, b, j, z, g, d, run, _⟩ := o
  obtain ⟨lo, hi, eq⟩ := duration d.issue
  refine ⟨z, n, s, t, fs, y, w, b, j, g, d, lo, hi, eq, fun k => ?_⟩
  obtain ⟨bound, _, resume⟩ := first run (terminal (choice x e)) k
  exact ⟨bound, fun v p => ⟨resume v p, d.issue.prefix_memory g p⟩⟩

#print axioms Occurrence.cuts

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
