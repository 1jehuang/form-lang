import FormLang.Architecture.ServiceResidentCustodyCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

/-- A charged packet stays stale even when resubmitted in a different slot. -/
theorem Observed.stale {p a ps z es} (obs : Observed ps es) (ok : replay p a ps = some z)
    {e : Entry} (seen : e ∈ es) {h : Header} {m n : Book} {s : State} {d retained rows : Bytes}
    {t : Turn} {b : Batch} {f : Sys.KServiceSession.Frame}
    (here : m.lookup f.owner = some z) (packet : f ∈ b.submitted) (same : f.packet = e.frame.packet)
    (turn : Stream.step? h s d = some (.turn t)) (batch : readBatch h s retained = some (b, [])) :
    Sys.KResident.Review.confirm? h s m d retained rows ≠ some (n, true) := by
  have link := (Grant.Restart.execute ok).choose_spec.prefixes _ (obs.charged ok)
  obtain ⟨js, sub, matched⟩ := link.selected
  have hit := List.mem_map_of_mem (f := fun x : Entry => Grant.Restart.frame p x.frame) seen
  rw [matched.packets] at hit
  obtain ⟨j, mem, eq⟩ := List.mem_map.mp hit
  have paid := (sub.trans (Grant.Restart.granted_sub _)).subset mem
  refine Grant.Restart.replay_denied link.trace paid here packet rfl
    (q := {j.q with owner := f.owner}) ?_ (Nat.le_refl _) turn batch
  obtain ⟨_, fits, enc⟩ := Sys.KService.Wire.decode_iff.mp j.decoded
  rw [eq] at enc
  apply Sys.KService.Wire.decode_iff.mpr
  exact ⟨rfl, fits, by rw [same]; exact enc⟩

#print axioms Observed.stale

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
